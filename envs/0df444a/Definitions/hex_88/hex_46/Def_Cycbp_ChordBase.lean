-- Prove2me | Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
-- name    : Cycbp_ChordBase
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:53:33.245235+00:00
-- url     : https://prove2.me/theorems/88462bff-27a5-500b-9c45-74d3a83b506d
-- title:
--   Cycle coordinates modulo $k$, block certificates, and the graph $J(k,j)$ (cycle plus one chord) with its reflection
-- statement:
--   This bundle provides the coordinate system and the graph family used in the analysis of the $C_k$-process on a $k$-cycle with one chord.
--
--   **Coordinates.** For $k>0$ and $x\in\mathbb Z$, `cv hk x` $=c_x$ is the vertex $x \bmod k$ of `Fin k` (least nonnegative residue). The proved lemma `cv_val` records that its value is $x \bmod k$.
--
--   **Blocks.** A block `Blk` has a start $s\in\mathbb Z$, a direction `up` and a length `len`; its $u$-th vertex is $s+u$ if `up` and $s-u$ otherwise (`Blk.val`), its last vertex is `val (len-1)`, and `lo`, `hi` are the ends of the integer interval it covers. `Disj b b'` says the two intervals are disjoint. For a list of blocks, `bval` gives the vertex at position $t$ of their concatenation (value $0$ past the end), `btot` the total length, and `blast` the last vertex of the last block ($0$ for the empty list). A certificate is such a list of runs of consecutive cycle vertices joined by jumps.
--
--   **The graph $J(k,j)$.** `Jg k j` is the graph on `Fin k` in which distinct $u,v$ are adjacent iff $v-u\equiv \pm1 \pmod k$ or $\{u,v\}=\{0,j\}$: the cycle $c_0c_1\cdots c_{k-1}c_0$ together with the chord $c_0c_j$. `JJ k j i` $=J_i$ is the graph after $i$ rounds of the $C_k$-process started at $J(k,j)$.
--
--   **Reflection.** `sigF hk j` maps $c_u\mapsto c_{j-u}$; the proved lemmas `sigF_val`, `sigF_sigF`, `sigF_inj` give its value, show it is an involution and hence injective, and `sig` packages it as an embedding `Fin k ↪ Fin k`.
--
--   The bundle also contains two tactic macros (`blk_tac`, `jumps`) for discharging the arithmetic side conditions of block certificates. These objects are used in the chord theorem, which follows the $C_k$-process on $J(k,j)$.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

/-! ## Monotonicity in the graph, (Mono) -/

/-! ## Integer coordinates on `Fin k` -/

section Coord

variable {k : ℕ}

/-- The cycle vertex `c_x`, `x` read modulo `k`. -/
def cv (hk : 0 < k) (x : ℤ) : Fin k :=
  ⟨(x % (k : ℤ)).toNat, by
    have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos x (show (0 : ℤ) < k by omega)
    omega⟩

theorem cv_val (hk : 0 < k) (x : ℤ) : ((cv hk x).val : ℤ) = x % k := by
  have h1 := Int.emod_nonneg x (show (k : ℤ) ≠ 0 by omega)
  simp only [cv]
  omega

end Coord

/-! ## Certificates from blocks -/

/-- A block: the run `s, s ± 1, …` of `len` cycle vertices, upwards if `up`. -/
structure Blk where
  s : ℤ
  up : Bool
  len : ℕ

namespace Blk

def val (b : Blk) (u : ℕ) : ℤ := if b.up then b.s + u else b.s - u
def last (b : Blk) : ℤ := b.val (b.len - 1)
def lo (b : Blk) : ℤ := if b.up then b.s else b.s - ((b.len : ℤ) - 1)
def hi (b : Blk) : ℤ := if b.up then b.s + ((b.len : ℤ) - 1) else b.s

end Blk

/-- Disjoint blocks (as intervals). -/
def Disj (b b' : Blk) : Prop := b.hi < b'.lo ∨ b'.hi < b.lo

/-- The vertex at position `t` of the concatenated blocks. -/
def bval : List Blk → ℕ → ℤ
  | [], _ => 0
  | b :: bs, t => if t < b.len then b.val t else bval bs (t - b.len)

def btot : List Blk → ℕ
  | [] => 0
  | b :: bs => b.len + btot bs

/-- The last vertex of the last block. -/
def blast : List Blk → ℤ
  | [] => 0
  | [b] => b.last
  | _ :: b :: bs => blast (b :: bs)

/-! ## The graph J(k,j) -/

section J

variable {k : ℕ}

/-- `J(k,j)` on `Fin k`: the cycle `0, 1, …, k-1, 0` and the chord `0 j`. -/
def Jg (k j : ℕ) : SimpleGraph (Fin k) where
  Adj u v := u ≠ v ∧ (((v.val : ℤ) - u.val) % k = 1 ∨ ((u.val : ℤ) - v.val) % k = 1 ∨
    (u.val = 0 ∧ v.val = j) ∨ (u.val = j ∧ v.val = 0))
  symm := ⟨fun u v h => ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

/-- `J_i`, the graph after `i` rounds on `J(k,j)`. -/
abbrev JJ (k j i : ℕ) : SimpleGraph (Fin k) := proc k (Jg k j) i

/-- The symmetry `σ : c_x ↦ c_{j-x}` of `J(k,j)`. -/
def sigF (hk : 0 < k) (j : ℕ) (u : Fin k) : Fin k := cv hk ((j : ℤ) - u.val)

theorem sigF_val (hk : 0 < k) (j : ℕ) (u : Fin k) :
    ((sigF hk j u).val : ℤ) = ((j : ℤ) - u.val) % k := cv_val hk _

theorem sigF_sigF (hk : 0 < k) (j : ℕ) (u : Fin k) : sigF hk j (sigF hk j u) = u := by
  apply Fin.ext
  have h : ((sigF hk j (sigF hk j u)).val : ℤ) = u.val := by
    rw [sigF_val, sigF_val, Int.sub_emod, Int.emod_emod_of_dvd _ (dvd_refl _), ← Int.sub_emod,
      show (j : ℤ) - ((j : ℤ) - u.val) = u.val by ring]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast h

theorem sigF_inj (hk : 0 < k) (j : ℕ) : Function.Injective (sigF hk j) := by
  intro u v h
  rw [← sigF_sigF hk j u, ← sigF_sigF hk j v, h]

def sig (hk : 0 < k) (j : ℕ) : Fin k ↪ Fin k := ⟨sigF hk j, sigF_inj hk j⟩

end J

/-! ## Using certificates on `J_i` -/

end Cycbp


