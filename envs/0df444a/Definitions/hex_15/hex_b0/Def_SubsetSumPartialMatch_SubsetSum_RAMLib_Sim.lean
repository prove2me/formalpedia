-- Prove2me | Definitions.hex_15.hex_b0.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Sim
-- name    : SubsetSumPartialMatch_SubsetSum_RAMLib_Sim
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:53:22.053799+00:00
-- url     : https://prove2.me/theorems/15b0e1bf-d9bd-5315-8c2d-79090b042677
-- title:
--   RAM library III: black-box simulation of a program in a memory frame
-- statement:
--   Black-box simulation of a deterministic RAM program inside a memory frame.
--
--   Fix a scale $K$ and a frame index $j$. Cell $i$ of frame $j$ is the address
--   $$\varphi_{K,j}(i) = (i+1)K + j .$$
--   The simulating program keeps $K$ in a register $r_K$, $j$ in a register $r_J$, and uses five scratch cells $s,\dots,s+4$; all of these lie below $K$, hence outside every frame, and for $0\le j<K$ distinct pairs $(i,j)$ give distinct addresses. Let
--   $$W = \lambda(K) + \lambda(j) + \lambda(s+5) + \lambda(r_K) + \lambda(r_J)$$
--   where $\lambda$ is the bit length of a word.
--
--   For any program $Q$ the block `simBlock R Q` translates each instruction of $Q$ into a chunk of exactly 20 instructions that performs the same operation on frame $j$ (computing frame addresses at run time with one multiplication and one addition), and translates jumps of $Q$ into jumps between chunks; jumps beyond the end of $Q$ go to the exit of the block.
--
--   **Theorem (black-box call).** Let $Q$ be deterministic (it contains no coin toss). Suppose $Q$ on input $w$ outputs $u$ and halts with charged cost at most $T$. Start the block in a configuration with $\mathrm{mem}(r_K)=K$, $\mathrm{mem}(r_J)=j$ and frame $j$ holding the initial memory of $Q$ on $w$ (i.e. $\mathrm{mem}(\varphi_{K,j}(i)) = \mathrm{initMem}(w)(i)$ for all $i$). Then the block exits in a configuration in which
--
--   1. frame $j$ holds a memory $q$ whose output is $u$: $q(0) = |u|$ and $q(i+1) = u_i$;
--   2. every cell that is neither a scratch cell nor in frame $j$ is unchanged;
--   3. no random bits were used;
--   4. the charged cost increased by at most $200\,W\,T$.
--
--   The general form `spec_simBlock` starts from any configuration of $Q$ at program point $0$ and any number of steps after which $Q$ is halted. This lets an algorithm call previously proved RAM programs as subroutines while paying only a factor $O(\log K + \log j)$ in the logarithmic cost.
--
--   **Formalization Note** The frame correspondence is the predicate `Agree R K j m m' q`; `SimRegs.OK R K` requires $r_K, r_J < K$, $s+5\le K$, $r_K\ne r_J$ and both registers outside the scratch cells.
-- source:
--   Library for the logarithmic-cost random access machine defined in the platform definition SubsetSumPartialMatch_SubsetSum_RAM (mission 'Subset Sum via Partial Match'). Cost model: S. A. Cook and R. A. Reckhow, Time bounded random access machines, J. Comput. System Sci. 7 (1973) 354-375, Section 2 (logarithmic cost criterion); Hoare-style program reasoning after C. A. R. Hoare, An axiomatic basis for computer programming, CACM 12 (1969) 576-580.

import Mathlib
import Definitions.hex_14.hex_82.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Growth

/-!
# RAM library, part 3: running a black-box program in a memory frame

For a scale `K` and a frame index `j`, cell `i` of frame `j` is the address
`frameAddr K j i = (i + 1) K + j`. The main program keeps `K` and `j` in registers `rK`, `rJ`,
and uses five scratch cells `s, …, s+4`; all of these lie below `K`, hence outside every frame.

`simBlock R Q` translates each instruction of an arbitrary deterministic program `Q` into a
fixed-length chunk operating on frame `j`; jumps of `Q` beyond its end go to the exit.
The main theorem `spec_simBlock` says: if frame `j` holds the initial memory of `Q` on input
`inp`, and `Q` halts on `inp` with output `out` at cost at most `T`, then the block exits with
frame `j` holding `Q`'s final memory (so `out` at frame cells `0, 1, …`), all cells outside frame
`j` and the scratch cells unchanged, and charged cost at most `200 · W · T`, where
`W = wordLen K + wordLen j + adrLen (s+5) + adrLen rK + adrLen rJ`.
-/

namespace SubsetSumPartialMatch.SubsetSum

/-- Address of cell `i` of frame `j` at scale `K`. -/
def frameAddr (K j i : ℕ) : ℕ := (i + 1) * K + j

/-- Registers used by the simulation: `rK` holds `K`, `rJ` holds `j`, and `s, …, s+4` are
scratch cells. -/
structure SimRegs where
  rK : ℕ
  rJ : ℕ
  s : ℕ

/-- The registers are distinct and lie below `K` (so outside every frame). -/
def SimRegs.OK (R : SimRegs) (K : ℕ) : Prop :=
  R.rK < K ∧ R.rJ < K ∧ R.s + 5 ≤ K ∧ R.rK ≠ R.rJ ∧
    (R.rK < R.s ∨ R.s + 5 ≤ R.rK) ∧ (R.rJ < R.s ∨ R.s + 5 ≤ R.rJ)

/-- The cost factor of the simulation. -/
def SimRegs.W (R : SimRegs) (K j : ℕ) : ℕ :=
  wordLen K + wordLen j + adrLen (R.s + 5) + adrLen R.rK + adrLen R.rJ

/-- `a` is not one of the scratch cells. -/
def SimRegs.NotScr (R : SimRegs) (a : ℕ) : Prop := a < R.s ∨ R.s + 5 ≤ a

theorem frameAddr_inj {K j i i' : ℕ} (hK : 0 < K) (h : frameAddr K j i = frameAddr K j i') :
    i = i' := by
  unfold frameAddr at h
  have : (i + 1) * K = (i' + 1) * K := by omega
  have := Nat.eq_of_mul_eq_mul_right hK this
  omega

theorem le_frameAddr (K j i : ℕ) : K ≤ frameAddr K j i := by
  unfold frameAddr; nlinarith

theorem natAbs_frameAddr (K j i : ℕ) :
    (((i : ℤ) + 1) * (K : ℤ) + (j : ℤ)).natAbs = frameAddr K j i := by
  unfold frameAddr
  rw [show ((i : ℤ) + 1) * (K : ℤ) + (j : ℤ) = (((i + 1) * K + j : ℕ) : ℤ) by push_cast; ring]
  exact Int.natAbs_natCast _

theorem frameAddr_cast (K j i : ℕ) :
    ((frameAddr K j i : ℕ) : ℤ) = ((i : ℤ) + 1) * (K : ℤ) + (j : ℤ) := by
  unfold frameAddr; push_cast; ring

section W
variable {R : SimRegs} {K j : ℕ}

theorem SimRegs.one_le_W : 1 ≤ R.W K j := by
  have := one_le_wordLen (K : ℤ); unfold SimRegs.W; omega

theorem SimRegs.wK_le : wordLen (K : ℤ) ≤ R.W K j := by unfold SimRegs.W; omega
theorem SimRegs.wj_le : wordLen (j : ℤ) ≤ R.W K j := by unfold SimRegs.W; omega
theorem SimRegs.arK_le : adrLen R.rK ≤ R.W K j := by unfold SimRegs.W; omega
theorem SimRegs.arJ_le : adrLen R.rJ ≤ R.W K j := by unfold SimRegs.W; omega
theorem SimRegs.as_le {r : ℕ} (hr : r ≤ R.s + 5) : adrLen r ≤ R.W K j := by
  have := adrLen_mono hr; unfold SimRegs.W; omega

theorem wordLen_succ_le (a : ℕ) : wordLen ((a : ℤ) + 1) ≤ adrLen a + 2 := by
  have := wordLen_add_le (a : ℤ) 1; simp only [wordLen_one] at this; unfold adrLen; omega

theorem wordLen_frameAddr_le (a : ℕ) :
    wordLen (((a : ℤ) + 1) * (K : ℤ) + (j : ℤ)) ≤ adrLen a + 2 * R.W K j + 2 := by
  have h1 := wordLen_add_le (((a : ℤ) + 1) * (K : ℤ)) (j : ℤ)
  have h2 := wordLen_mul_le_add ((a : ℤ) + 1) (K : ℤ)
  have h3 := wordLen_succ_le a
  have := SimRegs.wK_le (R := R) (K := K) (j := j)
  have := SimRegs.wj_le (R := R) (K := K) (j := j)
  omega

end W

/-! ## Straight-line macros -/

/-- `s := (d+1) K + j`. -/
def vaddrCode (R : SimRegs) (d : ℕ) : List Instr :=
  [Instr.const R.s ((d : ℤ) + 1), Instr.mul R.s R.s R.rK, Instr.add R.s R.s R.rJ]

/-- `r := ((r)+1) K + j` using `s+3` as a temporary. -/
def faRCode (R : SimRegs) (r : ℕ) : List Instr :=
  [Instr.const (R.s + 3) 1, Instr.add r r (R.s + 3), Instr.mul r r R.rK, Instr.add r r R.rJ]

theorem execs_append (l₁ l₂ : List Instr) (ω : ℕ → Bool) (c : Config) :
    execs (l₁ ++ l₂) ω c = execs l₂ ω (execs l₁ ω c) := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons i l ih => exact ih _

section Macros
variable {R : SimRegs} {K j : ℕ} (hR : R.OK K) (ω : ℕ → Bool)
include hR

theorem execs_vaddr (d : ℕ) (c : Config) (hK : c.mem R.rK = K) (hJ : c.mem R.rJ = j) :
    (execs (vaddrCode R d) ω c).mem = Function.update c.mem R.s (frameAddr K j d : ℤ) ∧
    (execs (vaddrCode R d) ω c).coins = c.coins ∧
    (execs (vaddrCode R d) ω c).cost ≤ c.cost + 25 * adrLen d * R.W K j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  have nK : R.rK ≠ R.s := by omega
  have nJ : R.rJ ≠ R.s := by omega
  simp only [vaddrCode, execs, exec, Config.write, Function.update_self,
    Function.update_of_ne nK, Function.update_of_ne nJ, Function.update_idem, hK, hJ]
  refine ⟨?_, ?_, ?_⟩ <;> try first | trivial | rfl | (rw [frameAddr_cast])
  have e1 := wordLen_succ_le d
  have e2 := wordLen_mul_le_add ((d : ℤ) + 1) (K : ℤ)
  have a1 := R.as_le (K := K) (j := j) (r := R.s) (by omega)
  have a2 := SimRegs.arK_le (R := R) (K := K) (j := j)
  have a3 := SimRegs.arJ_le (R := R) (K := K) (j := j)
  have a4 := SimRegs.wK_le (R := R) (K := K) (j := j)
  have a5 := SimRegs.wj_le (R := R) (K := K) (j := j)
  have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
  have hD := one_le_adrLen d
  have m1 : wordLen ((d : ℤ) + 1) * wordLen (K : ℤ) ≤ (adrLen d + 2) * R.W K j :=
    Nat.mul_le_mul e1 a4
  have p1 : adrLen d * 1 ≤ adrLen d * R.W K j := Nat.mul_le_mul_left _ hW
  have p2 : 1 * R.W K j ≤ adrLen d * R.W K j := Nat.mul_le_mul_right _ hD
  have m1' : wordLen ((d : ℤ) + 1) * wordLen (K : ℤ) ≤ adrLen d * R.W K j + 2 * R.W K j := by
    rw [add_mul] at m1; exact m1
  linarith

theorem execs_faR (r : ℕ) (hr : R.s ≤ r ∧ r ≤ R.s + 4) (hr3 : r ≠ R.s + 3) (c : Config)
    (hK : c.mem R.rK = K) (hJ : c.mem R.rJ = j) :
    (execs (faRCode R r) ω c).mem = Function.update (Function.update c.mem (R.s + 3) 1) r
      ((c.mem r + 1) * K + j) ∧
    (execs (faRCode R r) ω c).coins = c.coins ∧
    (execs (faRCode R r) ω c).cost ≤ c.cost + 30 * wordLen (c.mem r) * R.W K j := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hR
  have nK : R.rK ≠ r := by omega
  have nJ : R.rJ ≠ r := by omega
  have nK3 : R.rK ≠ R.s + 3 := by omega
  have nJ3 : R.rJ ≠ R.s + 3 := by omega
  simp only [faRCode, execs, exec, Config.write, Function.update_self,
    Function.update_of_ne nK, Function.update_of_ne nJ, Function.update_of_ne nK3,
    Function.update_of_ne nJ3, Function.update_of_ne hr3,
    Function.update_idem, hK, hJ]
  refine ⟨?_, ?_, ?_⟩ <;> try first | trivial | rfl
  set x := c.mem r
  have e1 := wordLen_add_le x 1
  have e2 := wordLen_mul_le_add (x + 1) (K : ℤ)
  have a1 := R.as_le (K := K) (j := j) (r := r) (by omega)
  have a1' := R.as_le (K := K) (j := j) (r := R.s + 3) (by omega)
  have a2 := SimRegs.arK_le (R := R) (K := K) (j := j)
  have a3 := SimRegs.arJ_le (R := R) (K := K) (j := j)
  have a4 := SimRegs.wK_le (R := R) (K := K) (j := j)
  have a5 := SimRegs.wj_le (R := R) (K := K) (j := j)
  have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
  have hx := one_le_wordLen x
  simp only [wordLen_one] at e1
  have m1 : wordLen (x + 1) * wordLen (K : ℤ) ≤ (wordLen x + 2) * R.W K j :=
    Nat.mul_le_mul e1 a4
  have p1 : wordLen x * 1 ≤ wordLen x * R.W K j := Nat.mul_le_mul_left _ hW
  have p2 : 1 * R.W K j ≤ wordLen x * R.W K j := Nat.mul_le_mul_right _ hx
  have m1' : wordLen (x + 1) * wordLen (K : ℤ) ≤ wordLen x * R.W K j + 2 * R.W K j := by
    rw [add_mul] at m1; exact m1
  simp only [wordLen_one]
  linarith

end Macros

section Macros2
variable {R : SimRegs} {K j : ℕ} (hR : R.OK K) (ω : ℕ → Bool)
include hR

/-- `vaddr a; load r s`: `r := frame cell a`. -/
theorem execs_vload (a r : ℕ) (hr : R.s < r ∧ r ≤ R.s + 4) (c : Config)
    (hK : c.mem R.rK = K) (hJ : c.mem R.rJ = j) :
    (execs (vaddrCode R a ++ [Instr.load r R.s]) ω c).mem =
      Function.update (Function.update c.mem R.s (frameAddr K j a : ℤ)) r
        (c.mem (frameAddr K j a)) ∧
    (execs (vaddrCode R a ++ [Instr.load r R.s]) ω c).coins = c.coins ∧
    (execs (vaddrCode R a ++ [Instr.load r R.s]) ω c).cost ≤
      c.cost + 30 * (adrLen a + wordLen (c.mem (frameAddr K j a))) * R.W K j := by
  obtain ⟨m1, m2, m3⟩ := execs_vaddr hR ω a c hK hJ
  have hfa : frameAddr K j a ≠ R.s := by
    have := le_frameAddr K j a; have := hR.2.2.1; omega
  rw [execs_append]
  set c1 := execs (vaddrCode R a) ω c
  simp only [execs, exec, Config.write, m1, m2, Function.update_self, Int.natAbs_natCast,
    Function.update_of_ne hfa]
  refine ⟨?_, ?_, ?_⟩ <;> try first | trivial | rfl
  have w1 := frameAddr_cast K j a
  have w2 := wordLen_frameAddr_le (R := R) (K := K) (j := j) a
  have a1 := R.as_le (K := K) (j := j) (r := r) (by omega)
  have a2 := R.as_le (K := K) (j := j) (r := R.s) (by omega)
  have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
  have hD := one_le_adrLen a
  have hV := one_le_wordLen (c.mem (frameAddr K j a))
  set D := adrLen a
  set V := wordLen (c.mem (frameAddr K j a))
  rw [w1]
  have p1 : D * 1 ≤ D * R.W K j := Nat.mul_le_mul_left _ hW
  have p2 : V * 1 ≤ V * R.W K j := Nat.mul_le_mul_left _ hW
  have p3 : 1 * R.W K j ≤ D * R.W K j := Nat.mul_le_mul_right _ hD
  have e : 30 * (D + V) * R.W K j = 30 * (D * R.W K j) + 30 * (V * R.W K j) := by ring
  rw [e]
  rw [mul_assoc] at m3
  omega

/-- `vaddr d; store s r`: `frame cell d := r`. -/
theorem execs_vstore (d r : ℕ) (hr : R.s < r ∧ r ≤ R.s + 4) (c : Config)
    (hK : c.mem R.rK = K) (hJ : c.mem R.rJ = j) :
    (execs (vaddrCode R d ++ [Instr.store R.s r]) ω c).mem =
      Function.update (Function.update c.mem R.s (frameAddr K j d : ℤ)) (frameAddr K j d)
        (c.mem r) ∧
    (execs (vaddrCode R d ++ [Instr.store R.s r]) ω c).coins = c.coins ∧
    (execs (vaddrCode R d ++ [Instr.store R.s r]) ω c).cost ≤
      c.cost + 30 * (adrLen d + wordLen (c.mem r)) * R.W K j := by
  obtain ⟨m1, m2, m3⟩ := execs_vaddr hR ω d c hK hJ
  have hrs : r ≠ R.s := by omega
  rw [execs_append]
  simp only [execs, exec, Config.write, m1, m2, Function.update_self, Int.natAbs_natCast,
    Function.update_of_ne hrs]
  refine ⟨?_, ?_, ?_⟩ <;> try first | trivial | rfl
  have w1 := frameAddr_cast K j d
  have w2 := wordLen_frameAddr_le (R := R) (K := K) (j := j) d
  have a1 := R.as_le (K := K) (j := j) (r := r) (by omega)
  have a2 := R.as_le (K := K) (j := j) (r := R.s) (by omega)
  have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
  have hD := one_le_adrLen d
  have hV := one_le_wordLen (c.mem r)
  set D := adrLen d
  set V := wordLen (c.mem r)
  rw [w1]
  have p1 : D * 1 ≤ D * R.W K j := Nat.mul_le_mul_left _ hW
  have p2 : V * 1 ≤ V * R.W K j := Nat.mul_le_mul_left _ hW
  have p3 : 1 * R.W K j ≤ D * R.W K j := Nat.mul_le_mul_right _ hD
  have e : 30 * (D + V) * R.W K j = 30 * (D * R.W K j) + 30 * (V * R.W K j) := by ring
  rw [e]
  rw [mul_assoc] at m3
  omega

end Macros2

/-! ## Absolute value block -/

/-- `if r > 0 then skip else r := 0 - r` (needs `mem[s+4] = 0`). -/
def absBlock (R : SimRegs) (r : ℕ) : Block :=
  Block.ite r Block.skip (Block.straight [Instr.sub r (R.s + 4) r])

theorem spec_absBlock {R : SimRegs} {K j : ℕ} (ω : ℕ → Bool) (r : ℕ)
    (hr : R.s ≤ r ∧ r < R.s + 4) :
    Spec ω (absBlock R r) (fun c => c.mem (R.s + 4) = 0)
      (fun c c' => c'.mem = Function.update c.mem r ((c.mem r).natAbs : ℤ) ∧
        c'.coins = c.coins ∧ c'.cost ≤ c.cost + 10 * wordLen (c.mem r) * R.W K j) := by
  have h4 : r ≠ R.s + 4 := by omega
  refine (spec_ite (spec_skip ω) (spec_straight ω _ (by simp [Instr.NonJump]))
    (pre := fun c => c.mem (R.s + 4) = 0) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).conseq
    (fun _ _ h => h) ?_
  intro c c' hc hc' h4c h
  have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
  have hx := one_le_wordLen (c.mem r)
  have a1 := R.as_le (K := K) (j := j) (r := r) (by omega)
  have a2 := R.as_le (K := K) (j := j) (r := R.s + 4) (by omega)
  have p2 : wordLen (c.mem r) * 1 ≤ wordLen (c.mem r) * R.W K j := Nat.mul_le_mul_left _ hW
  have p3 : 1 * R.W K j ≤ wordLen (c.mem r) * R.W K j := Nat.mul_le_mul_right _ hx
  have e : 10 * wordLen (c.mem r) * R.W K j = 10 * (wordLen (c.mem r) * R.W K j) := by ring
  rcases h with ⟨hpos, h⟩ | ⟨hneg, c₂, hc₂, h, rfl⟩
  · subst h
    refine ⟨?_, rfl, ?_⟩
    · have : ((c.mem r).natAbs : ℤ) = c.mem r := by omega
      simp [this]
    · simp only [Config.tick_cost, testCost]; rw [e]; omega
  · subst h
    simp only [execs, exec, Config.write, Config.tick, h4c]
    refine ⟨?_, ?_, ?_⟩ <;> try first | trivial | rfl
    · have : (0 - c.mem r) = ((c.mem r).natAbs : ℤ) := by omega
      simp [this]
    · simp only [testCost, wordLen_zero]
      rw [e]; omega

/-! ## What a non-jump instruction writes -/

/-- The cell written by a non-jump instruction. -/
def wAddr (i : Instr) (c : Config) : ℕ :=
  match i with
  | .const d _ => d
  | .add d _ _ => d
  | .sub d _ _ => d
  | .mul d _ _ => d
  | .div d _ _ => d
  | .mod d _ _ => d
  | .load d _ => d
  | .store a _ => (c.mem a).natAbs
  | .rand d => d
  | _ => 0

/-- The value written by a non-jump, non-coin instruction. -/
def wVal (i : Instr) (c : Config) : ℤ :=
  match i with
  | .const _ v => v
  | .add _ a b => c.mem a + c.mem b
  | .sub _ a b => c.mem a - c.mem b
  | .mul _ a b => c.mem a * c.mem b
  | .div _ a b => c.mem a / c.mem b
  | .mod _ a b => c.mem a % c.mem b
  | .load _ a => c.mem (c.mem a).natAbs
  | .store _ s => c.mem s
  | _ => 0

/-- A non-jump instruction other than a coin toss writes `wVal` at `wAddr`. -/
theorem exec_mem_eq (i : Instr) (hi : i.NonJump) (hr : ∀ d, i ≠ Instr.rand d) (ω : ℕ → Bool)
    (c : Config) : (exec i ω c).mem = Function.update c.mem (wAddr i c) (wVal i c) := by
  cases i <;> simp_all [exec, Config.write, wAddr, wVal, Instr.NonJump]

/-! ## Chunks -/

/-- The straight-line chunk for a binary operation `mk d a b`. -/
def binCode (R : SimRegs) (mk : ℕ → ℕ → ℕ → Instr) (d a b : ℕ) : List Instr :=
  (vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ++ ((vaddrCode R b ++ [Instr.load (R.s + 2) R.s]) ++
    ([mk (R.s + 1) (R.s + 1) (R.s + 2)] ++ (vaddrCode R d ++ [Instr.store R.s (R.s + 1)])))

/-- The straight-line chunk for `const d v`. -/
def constCode (R : SimRegs) (d : ℕ) (v : ℤ) : List Instr :=
  [Instr.const (R.s + 1) v] ++ (vaddrCode R d ++ [Instr.store R.s (R.s + 1)])

/-- The chunk for `load d a`. -/
def loadBlock (R : SimRegs) (d a : ℕ) : Block :=
  (Block.straight ((vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ++ [Instr.const (R.s + 4) 0])).seq
    ((absBlock R (R.s + 1)).seq
      (Block.straight (faRCode R (R.s + 1) ++ ([Instr.load (R.s + 1) (R.s + 1)] ++
        (vaddrCode R d ++ [Instr.store R.s (R.s + 1)])))))

/-- The chunk for `store a s'`. -/
def storeBlock (R : SimRegs) (a s' : ℕ) : Block :=
  (Block.straight ((vaddrCode R s' ++ [Instr.load (R.s + 2) R.s]) ++
      ((vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ++ [Instr.const (R.s + 4) 0]))).seq
    ((absBlock R (R.s + 1)).seq
      (Block.straight (faRCode R (R.s + 1) ++ [Instr.store (R.s + 1) (R.s + 2)])))

/-- The block part of the chunk of a `Q` instruction (for jumps only the operand fetch). -/
def chunkBlock (R : SimRegs) (i : Instr) : Block :=
  match i with
  | .const d v => Block.straight (constCode R d v)
  | .add d a b => Block.straight (binCode R Instr.add d a b)
  | .sub d a b => Block.straight (binCode R Instr.sub d a b)
  | .mul d a b => Block.straight (binCode R Instr.mul d a b)
  | .div d a b => Block.straight (binCode R Instr.div d a b)
  | .mod d a b => Block.straight (binCode R Instr.mod d a b)
  | .load d a => loadBlock R d a
  | .store a s' => storeBlock R a s'
  | .jumpPos c _ => Block.straight (vaddrCode R c ++ [Instr.load (R.s + 1) R.s])
  | .jump _ => Block.skip
  | .rand _ => Block.skip

theorem chunkBlock_len_le (R : SimRegs) (i : Instr) : (chunkBlock R i).len ≤ 18 := by
  cases i <;> simp [chunkBlock, Block.straight, binCode, constCode, loadBlock, storeBlock,
    Block.seq, absBlock, Block.ite, Block.skip, vaddrCode, faRCode]

theorem chunkBlock_noRand (R : SimRegs) (i : Instr) : (chunkBlock R i).NoRand := by
  intro b d hd
  cases i <;> simp [chunkBlock, Block.straight, binCode, constCode, loadBlock, storeBlock,
    Block.seq, absBlock, Block.ite, Block.skip, vaddrCode, faRCode] at hd

/-! ### Chunk correctness -/

/-- `m'` agrees with `m` outside the scratch cells and frame `j`, and frame `j` of `m'` is `qm`. -/
def Agree (R : SimRegs) (K j : ℕ) (m m' qm : ℕ → ℤ) : Prop :=
  (∀ n, m' (frameAddr K j n) = qm n) ∧
    ∀ a, R.NotScr a → (∀ n, a ≠ frameAddr K j n) → m' a = m a

theorem frameAddr_ne_of_lt {K j n r : ℕ} (hr : r < K) : frameAddr K j n ≠ r := by
  have := le_frameAddr K j n; omega

section AgreeS
variable {R : SimRegs} {K j : ℕ} {m m' qm : ℕ → ℤ}

theorem agree_refl (h : ∀ n, m (frameAddr K j n) = qm n) : Agree R K j m m qm :=
  ⟨h, fun _ _ _ => rfl⟩

theorem Agree.scr (h : Agree R K j m m' qm) (hK : R.s + 5 ≤ K) {r : ℕ}
    (hr : R.s ≤ r ∧ r < R.s + 5) (v : ℤ) : Agree R K j m (Function.update m' r v) qm := by
  refine ⟨fun n => ?_, fun a ha hn => ?_⟩
  · rw [Function.update_of_ne (frameAddr_ne_of_lt (by omega))]; exact h.1 n
  · have : a ≠ r := by unfold SimRegs.NotScr at ha; omega
    rw [Function.update_of_ne this]; exact h.2 a ha hn

theorem Agree.frame (h : Agree R K j m m' qm) (hK : 0 < K) (d : ℕ) (v : ℤ) :
    Agree R K j m (Function.update m' (frameAddr K j d) v) (Function.update qm d v) := by
  refine ⟨fun n => ?_, fun a ha hn => ?_⟩
  · by_cases hnd : n = d
    · subst hnd; simp
    · have : frameAddr K j n ≠ frameAddr K j d := fun e => hnd (frameAddr_inj hK e)
      rw [Function.update_of_ne this, Function.update_of_ne hnd]; exact h.1 n
  · rw [Function.update_of_ne (hn d)]; exact h.2 a ha hn

theorem Agree.reg (h : Agree R K j m m' qm) (hR : R.OK K) :
    m' R.rK = m R.rK ∧ m' R.rJ = m R.rJ := by
  obtain ⟨h1, h2, h3, _, h5, h6⟩ := hR
  exact ⟨h.2 _ (by unfold SimRegs.NotScr; omega) (fun n => (frameAddr_ne_of_lt (j := j) (n := n) h1).symm),
    h.2 _ (by unfold SimRegs.NotScr; omega) (fun n => (frameAddr_ne_of_lt (j := j) (n := n) h2).symm)⟩

theorem Agree.trans {m'' qm' : ℕ → ℤ} (h : Agree R K j m m' qm) (h' : Agree R K j m' m'' qm') :
    Agree R K j m m'' qm' :=
  ⟨h'.1, fun a ha hn => (h'.2 a ha hn).trans (h.2 a ha hn)⟩

end AgreeS

/-- Precondition of a chunk: `K`, `j` in their registers and frame `j` agreeing with `cq`. -/
def ChunkPre (R : SimRegs) (K j : ℕ) (cq : Config) (c : Config) : Prop :=
  c.mem R.rK = K ∧ c.mem R.rJ = j ∧ ∀ n, c.mem (frameAddr K j n) = cq.mem n

/-- Postcondition of the chunk of a non-jump instruction `i` executed by `Q` at `cq`: frame `j`
now holds the memory of `Q` after `i`, nothing else outside the scratch cells changed, and the
cost grew by less than `200 W` times the charge of `i` (leaving room for one jump). -/
def ChunkPost (R : SimRegs) (K j : ℕ) (i : Instr) (cq : Config) (c c' : Config) : Prop :=
  c'.coins = c.coins ∧ Agree R K j c.mem c'.mem (exec i blankTape cq).mem ∧
  c'.cost + 1 + 200 * R.W K j * cq.cost ≤ c.cost + 200 * R.W K j * (exec i blankTape cq).cost

theorem two_mul_wordLen_ge (x y : ℤ) : wordLen x + wordLen y ≤ 2 * (wordLen x * wordLen y) := by
  have := add_le_mul_of_one_le (one_le_wordLen x) (one_le_wordLen y)
  have := Nat.mul_le_mul (one_le_wordLen x) (one_le_wordLen y)
  omega

section Chunks
variable {R : SimRegs} {K j : ℕ} (hR : R.OK K) (ω : ℕ → Bool)
include hR

theorem spec_binChunk (mk : ℕ → ℕ → ℕ → Instr) (f : ℤ → ℤ → ℤ) (g : ℤ → ℤ → ℕ)
    (hmk : ∀ (d a b : ℕ) (ω : ℕ → Bool) (c : Config), exec (mk d a b) ω c =
      c.write d (f (c.mem a) (c.mem b)) (1 + adrLen d + adrLen a + adrLen b + g (c.mem a) (c.mem b)))
    (hnj : ∀ d a b, (mk d a b).NonJump)
    (hfg : ∀ x y, wordLen (f x y) ≤ g x y) (hg : ∀ x y, wordLen x + wordLen y ≤ 2 * g x y)
    (d a b : ℕ) (cq : Config) :
    Spec ω (Block.straight (binCode R mk d a b)) (ChunkPre R K j cq)
      (ChunkPost R K j (mk d a b) cq) := by
  refine (spec_straight ω _ ?_).conseq (fun _ _ _ => trivial) ?_
  · intro i hi
    simp only [binCode, vaddrCode, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hi
    rcases hi with ((h | h | h) | h) | ((h | h | h) | h) | h | (h | h | h) | h <;>
      first | (subst h; exact hnj _ _ _) | (subst h; trivial)
  intro c c' _ _ ⟨hK, hJ, hag⟩ hc'
  subst hc'
  have hs5 : R.s + 5 ≤ K := hR.2.2.1
  have hK0 : 0 < K := by omega
  have A0 : Agree R K j c.mem c.mem cq.mem := agree_refl hag
  obtain ⟨m1, k1, c1⟩ := execs_vload hR ω a (R.s + 1) (by omega) c hK hJ
  set e1 := execs (vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ω c with he1
  have A1 : Agree R K j c.mem e1.mem cq.mem := by
    rw [m1]; exact (A0.scr hs5 (by omega) _).scr hs5 (by omega) _
  have hK1 : e1.mem R.rK = K := (A1.reg hR).1.trans hK
  have hJ1 : e1.mem R.rJ = j := (A1.reg hR).2.trans hJ
  obtain ⟨m2, k2, c2⟩ := execs_vload hR ω b (R.s + 2) (by omega) e1 hK1 hJ1
  set e2 := execs (vaddrCode R b ++ [Instr.load (R.s + 2) R.s]) ω e1 with he2
  have A2 : Agree R K j c.mem e2.mem cq.mem := by
    rw [m2]; exact (A1.scr hs5 (by omega) _).scr hs5 (by omega) _
  have hK2 : e2.mem R.rK = K := (A2.reg hR).1.trans hK
  have hJ2 : e2.mem R.rJ = j := (A2.reg hR).2.trans hJ
  set x := cq.mem a
  set y := cq.mem b
  have hx : e2.mem (R.s + 1) = x := by
    rw [m2, Function.update_of_ne (show R.s + 1 ≠ R.s + 2 by omega),
      Function.update_of_ne (show R.s + 1 ≠ R.s by omega), m1, Function.update_self, hag]
  have hy : e2.mem (R.s + 2) = y := by
    rw [m2, Function.update_self, A1.1]
  rw [hag] at c1
  rw [A1.1] at c2
  set e3 := exec (mk (R.s + 1) (R.s + 1) (R.s + 2)) ω e2 with he3
  have m3 : e3.mem = Function.update e2.mem (R.s + 1) (f x y) := by
    rw [he3, hmk, hx, hy]; rfl
  have c3 : e3.cost = e2.cost + (1 + adrLen (R.s + 1) + adrLen (R.s + 1) + adrLen (R.s + 2) +
      g x y) := by rw [he3, hmk, hx, hy]; rfl
  have k3 : e3.coins = e2.coins := by rw [he3, hmk]; rfl
  have A3 : Agree R K j c.mem e3.mem cq.mem := by rw [m3]; exact A2.scr hs5 (by omega) _
  have hK3 : e3.mem R.rK = K := (A3.reg hR).1.trans hK
  have hJ3 : e3.mem R.rJ = j := (A3.reg hR).2.trans hJ
  have hv : e3.mem (R.s + 1) = f x y := by rw [m3, Function.update_self]
  obtain ⟨m4, k4, c4⟩ := execs_vstore hR ω d (R.s + 1) (by omega) e3 hK3 hJ3
  rw [hv] at c4 m4
  have e4eq : execs (binCode R mk d a b) ω c =
      execs (vaddrCode R d ++ [Instr.store R.s (R.s + 1)]) ω e3 := by
    simp only [binCode, execs_append, execs_cons, execs_nil]; rfl
  have hq : exec (mk d a b) blankTape cq = cq.write d (f x y)
      (1 + adrLen d + adrLen a + adrLen b + g x y) := hmk d a b blankTape cq
  rw [e4eq]; unfold ChunkPost; rw [hq]; dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [k4, k3, k2, k1]
  · rw [m4]; exact (A3.scr hs5 (by omega) _).frame hK0 d _
  · simp only [Config.write]
    have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
    have a1 := R.as_le (K := K) (j := j) (r := R.s + 1) (by omega)
    have a2 := R.as_le (K := K) (j := j) (r := R.s + 2) (by omega)
    have f1 := Nat.mul_le_mul_right (R.W K j) (hg x y)
    have f2 := Nat.mul_le_mul_right (R.W K j) (hfg x y)
    have f3 : g x y * 1 ≤ g x y * R.W K j := Nat.mul_le_mul_left _ hW
    nlinarith

theorem spec_addChunk (d a b : ℕ) (cq : Config) :
    Spec ω (chunkBlock R (.add d a b)) (ChunkPre R K j cq) (ChunkPost R K j (.add d a b) cq) :=
  spec_binChunk hR ω Instr.add (· + ·) (fun x y => wordLen x + wordLen y)
    (fun _ _ _ _ _ => by simp only [exec]; congr 1; ring) (fun _ _ _ => trivial)
    wordLen_add_le (fun _ _ => by omega) d a b cq

theorem spec_subChunk (d a b : ℕ) (cq : Config) :
    Spec ω (chunkBlock R (.sub d a b)) (ChunkPre R K j cq) (ChunkPost R K j (.sub d a b) cq) :=
  spec_binChunk hR ω Instr.sub (· - ·) (fun x y => wordLen x + wordLen y)
    (fun _ _ _ _ _ => by simp only [exec]; congr 1; ring) (fun _ _ _ => trivial)
    wordLen_sub_le (fun _ _ => by omega) d a b cq

theorem spec_mulChunk (d a b : ℕ) (cq : Config) :
    Spec ω (chunkBlock R (.mul d a b)) (ChunkPre R K j cq) (ChunkPost R K j (.mul d a b) cq) :=
  spec_binChunk hR ω Instr.mul (· * ·) (fun x y => wordLen x * wordLen y)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => trivial) wordLen_mul_le two_mul_wordLen_ge d a b cq

theorem spec_divChunk (d a b : ℕ) (cq : Config) :
    Spec ω (chunkBlock R (.div d a b)) (ChunkPre R K j cq) (ChunkPost R K j (.div d a b) cq) :=
  spec_binChunk hR ω Instr.div (· / ·) (fun x y => wordLen x * wordLen y)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => trivial) wordLen_div_le_mul two_mul_wordLen_ge d a b cq

theorem spec_modChunk (d a b : ℕ) (cq : Config) :
    Spec ω (chunkBlock R (.mod d a b)) (ChunkPre R K j cq) (ChunkPost R K j (.mod d a b) cq) :=
  spec_binChunk hR ω Instr.mod (· % ·) (fun x y => wordLen x * wordLen y)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => trivial) wordLen_mod_le_mul two_mul_wordLen_ge d a b cq

theorem spec_constChunk (d : ℕ) (v : ℤ) (cq : Config) :
    Spec ω (chunkBlock R (.const d v)) (ChunkPre R K j cq) (ChunkPost R K j (.const d v) cq) := by
  refine (spec_straight ω _ ?_).conseq (fun _ _ _ => trivial) ?_
  · intro i hi
    simp only [constCode, vaddrCode, List.mem_append, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at hi
    rcases hi with h | (h | h | h) | h <;> (subst h; trivial)
  intro c c' _ _ ⟨hK, hJ, hag⟩ hc'
  subst hc'
  have hs5 : R.s + 5 ≤ K := hR.2.2.1
  have hK0 : 0 < K := by omega
  have A0 : Agree R K j c.mem c.mem cq.mem := agree_refl hag
  set e1 := exec (Instr.const (R.s + 1) v) ω c with he1
  have A1 : Agree R K j c.mem e1.mem cq.mem := A0.scr hs5 (by omega) _
  have hK1 : e1.mem R.rK = K := (A1.reg hR).1.trans hK
  have hJ1 : e1.mem R.rJ = j := (A1.reg hR).2.trans hJ
  obtain ⟨m4, k4, c4⟩ := execs_vstore hR ω d (R.s + 1) (by omega) e1 hK1 hJ1
  have hv : e1.mem (R.s + 1) = v := by simp [he1, exec, Config.write]
  rw [hv] at c4 m4
  have e4eq : execs (constCode R d v) ω c =
      execs (vaddrCode R d ++ [Instr.store R.s (R.s + 1)]) ω e1 := by
    simp only [constCode, execs_append, execs_cons, execs_nil]; rfl
  unfold ChunkPost; dsimp only; rw [e4eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [k4]; simp [he1, exec, Config.write]
  · rw [m4]; exact (A1.scr hs5 (by omega) _).frame hK0 d _
  · have c1 : e1.cost = c.cost + (1 + adrLen (R.s + 1) + wordLen v) := by
      simp [he1, exec, Config.write]
    have hq : (exec (.const d v) blankTape cq).cost = cq.cost + (1 + adrLen d + wordLen v) := rfl
    rw [hq]
    have f4 : adrLen d * 1 ≤ adrLen d * R.W K j :=
      Nat.mul_le_mul_left _ (SimRegs.one_le_W (R := R) (K := K) (j := j))
    have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
    have a1 := R.as_le (K := K) (j := j) (r := R.s + 1) (by omega)
    have f3 : wordLen v * 1 ≤ wordLen v * R.W K j := Nat.mul_le_mul_left _ hW
    nlinarith

theorem spec_loadChunk (d a : ℕ) (cq : Config) :
    Spec ω (chunkBlock R (.load d a)) (ChunkPre R K j cq) (ChunkPost R K j (.load d a) cq) := by
  have hs5 : R.s + 5 ≤ K := hR.2.2.1
  have hK0 : 0 < K := by omega
  have h := spec_seq (spec_straight ω ((vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ++
      [Instr.const (R.s + 4) 0]) (by simp [vaddrCode, Instr.NonJump]))
    (spec_seq (spec_absBlock (R := R) (K := K) (j := j) ω (R.s + 1) (by omega))
      (spec_straight ω (faRCode R (R.s + 1) ++ ([Instr.load (R.s + 1) (R.s + 1)] ++
        (vaddrCode R d ++ [Instr.store R.s (R.s + 1)]))) (by simp [faRCode, vaddrCode, Instr.NonJump]))
      (fun _ _ _ _ _ _ => trivial))
    (fun c c' _ _ _ hc' => by subst hc'; simp [execs_append, execs, exec, Config.write])
  refine h.conseq (fun _ _ _ => trivial) ?_
  intro c c'' _ _ ⟨hK, hJ, hag⟩ ⟨c1, _, hc1, c2, _, ⟨m2, k2, cost2⟩, hc''⟩
  subst hc1 hc''
  have A0 : Agree R K j c.mem c.mem cq.mem := agree_refl hag
  obtain ⟨m1, k1, cost1⟩ := execs_vload hR ω a (R.s + 1) (by omega) c hK hJ
  set f1 := execs (vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ω c with hf1
  have e1eq : execs ((vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ++ [Instr.const (R.s + 4) 0]) ω c
      = exec (Instr.const (R.s + 4) 0) ω f1 := by
    rw [execs_append]; rfl
  rw [e1eq] at m2 k2 cost2
  simp only [exec, Config.write, wordLen_zero] at m2 k2 cost2
  set x := cq.mem a
  set u := x.natAbs
  set v := cq.mem u
  have hx1 : f1.mem (R.s + 1) = x := by rw [m1, Function.update_self, hag]
  have hx1' : Function.update f1.mem (R.s + 4) 0 (R.s + 1) = x := by
    rw [Function.update_of_ne (show R.s + 1 ≠ R.s + 4 by omega), hx1]
  rw [hx1'] at m2 cost2
  have A2 : Agree R K j c.mem c2.mem cq.mem := by
    rw [m2, m1]
    exact (((A0.scr hs5 (by omega) _).scr hs5 (by omega) _).scr hs5 (by omega) _).scr hs5
      (by omega) _
  have hK2 : c2.mem R.rK = K := (A2.reg hR).1.trans hK
  have hJ2 : c2.mem R.rJ = j := (A2.reg hR).2.trans hJ
  have hu2 : c2.mem (R.s + 1) = u := by rw [m2, Function.update_self]
  obtain ⟨m3, k3, cost3⟩ := execs_faR hR ω (R.s + 1) (by omega) (by omega) c2 hK2 hJ2
  set g1 := execs (faRCode R (R.s + 1)) ω c2 with hg1
  rw [hu2] at m3 cost3
  have hwu : wordLen (u : ℤ) = wordLen x := wordLen_natAbs x
  rw [hwu] at cost3
  have A3 : Agree R K j c.mem g1.mem cq.mem := by
    rw [m3]; exact (A2.scr hs5 (by omega) _).scr hs5 (by omega) _
  have hfa : g1.mem (R.s + 1) = (frameAddr K j u : ℤ) := by
    rw [m3, Function.update_self, frameAddr_cast]
  have hv1 : g1.mem (frameAddr K j u) = v := A3.1 u
  set g2 := exec (Instr.load (R.s + 1) (R.s + 1)) ω g1 with hg2
  have m4 : g2.mem = Function.update g1.mem (R.s + 1) v := by
    simp [hg2, exec, Config.write, hfa, hv1]
  have cost4 : g2.cost = g1.cost + (1 + adrLen (R.s + 1) + adrLen (R.s + 1) +
      wordLen ((frameAddr K j u : ℕ) : ℤ) + wordLen v) := by
    simp [hg2, exec, Config.write, hfa, hv1]
  have k4 : g2.coins = g1.coins := by simp [hg2, exec, Config.write]
  have A4 : Agree R K j c.mem g2.mem cq.mem := by rw [m4]; exact A3.scr hs5 (by omega) _
  have hK4 : g2.mem R.rK = K := (A4.reg hR).1.trans hK
  have hJ4 : g2.mem R.rJ = j := (A4.reg hR).2.trans hJ
  have hv4 : g2.mem (R.s + 1) = v := by rw [m4, Function.update_self]
  obtain ⟨m5, k5, cost5⟩ := execs_vstore hR ω d (R.s + 1) (by omega) g2 hK4 hJ4
  rw [hv4] at m5 cost5
  have e3eq : execs (faRCode R (R.s + 1) ++ ([Instr.load (R.s + 1) (R.s + 1)] ++
      (vaddrCode R d ++ [Instr.store R.s (R.s + 1)]))) ω c2 =
      execs (vaddrCode R d ++ [Instr.store R.s (R.s + 1)]) ω g2 := by
    rw [execs_append, execs_append]; rfl
  have hq : exec (.load d a) blankTape cq =
      cq.write d v (1 + adrLen d + adrLen a + wordLen x + wordLen v) := rfl
  unfold ChunkPost; dsimp only; rw [e3eq, hq]
  refine ⟨?_, ?_, ?_⟩
  · rw [k5, k4, k3, k2, k1]
  · rw [m5]; exact (A4.scr hs5 (by omega) _).frame hK0 d _
  · simp only [Config.write]
    have wfa := wordLen_frameAddr_le (R := R) (K := K) (j := j) u
    rw [← frameAddr_cast] at wfa
    have hau : adrLen u = wordLen x := wordLen_natAbs x
    have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
    have a1 := R.as_le (K := K) (j := j) (r := R.s + 1) (by omega)
    have a4 := R.as_le (K := K) (j := j) (r := R.s + 4) (by omega)
    have f1' : wordLen x * 1 ≤ wordLen x * R.W K j := Nat.mul_le_mul_left _ hW
    have f2' : wordLen v * 1 ≤ wordLen v * R.W K j := Nat.mul_le_mul_left _ hW
    have f3' : adrLen d * 1 ≤ adrLen d * R.W K j := Nat.mul_le_mul_left _ hW
    have f4' : adrLen a * 1 ≤ adrLen a * R.W K j := Nat.mul_le_mul_left _ hW
    rw [hag] at cost1
    rw [hau] at wfa
    linarith

theorem spec_storeChunk (a s' : ℕ) (cq : Config) :
    Spec ω (chunkBlock R (.store a s')) (ChunkPre R K j cq) (ChunkPost R K j (.store a s') cq) := by
  have hs5 : R.s + 5 ≤ K := hR.2.2.1
  have hK0 : 0 < K := by omega
  have h := spec_seq (spec_straight ω ((vaddrCode R s' ++ [Instr.load (R.s + 2) R.s]) ++
      ((vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ++ [Instr.const (R.s + 4) 0]))
      (by simp [vaddrCode, Instr.NonJump]))
    (spec_seq (spec_absBlock (R := R) (K := K) (j := j) ω (R.s + 1) (by omega))
      (spec_straight ω (faRCode R (R.s + 1) ++ [Instr.store (R.s + 1) (R.s + 2)])
        (by simp [faRCode, Instr.NonJump]))
      (fun _ _ _ _ _ _ => trivial))
    (fun c c' _ _ _ hc' => by subst hc'; simp [execs_append, execs, exec, Config.write])
  refine h.conseq (fun _ _ _ => trivial) ?_
  intro c c'' _ _ ⟨hK, hJ, hag⟩ ⟨c1, _, hc1, c2, _, ⟨m2, k2, cost2⟩, hc''⟩
  subst hc1 hc''
  have A0 : Agree R K j c.mem c.mem cq.mem := agree_refl hag
  obtain ⟨m0, k0, cost0⟩ := execs_vload hR ω s' (R.s + 2) (by omega) c hK hJ
  set f0 := execs (vaddrCode R s' ++ [Instr.load (R.s + 2) R.s]) ω c with hf0
  have A0' : Agree R K j c.mem f0.mem cq.mem := by
    rw [m0]; exact (A0.scr hs5 (by omega) _).scr hs5 (by omega) _
  have hK0' : f0.mem R.rK = K := (A0'.reg hR).1.trans hK
  have hJ0' : f0.mem R.rJ = j := (A0'.reg hR).2.trans hJ
  obtain ⟨m1, k1, cost1⟩ := execs_vload hR ω a (R.s + 1) (by omega) f0 hK0' hJ0'
  set f1 := execs (vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ω f0 with hf1
  have e1eq : execs ((vaddrCode R s' ++ [Instr.load (R.s + 2) R.s]) ++
      ((vaddrCode R a ++ [Instr.load (R.s + 1) R.s]) ++ [Instr.const (R.s + 4) 0])) ω c
      = exec (Instr.const (R.s + 4) 0) ω f1 := by
    rw [execs_append, execs_append]; rfl
  rw [e1eq] at m2 k2 cost2
  simp only [exec, Config.write, wordLen_zero] at m2 k2 cost2
  set x := cq.mem a
  set y := cq.mem s'
  set u := x.natAbs
  have hx1 : f1.mem (R.s + 1) = x := by rw [m1, Function.update_self, A0'.1]
  have hx1' : Function.update f1.mem (R.s + 4) 0 (R.s + 1) = x := by
    rw [Function.update_of_ne (show R.s + 1 ≠ R.s + 4 by omega), hx1]
  rw [hx1'] at m2 cost2
  have A2 : Agree R K j c.mem c2.mem cq.mem := by
    rw [m2, m1]
    exact (((A0'.scr hs5 (by omega) _).scr hs5 (by omega) _).scr hs5 (by omega) _).scr hs5
      (by omega) _
  have hK2 : c2.mem R.rK = K := (A2.reg hR).1.trans hK
  have hJ2 : c2.mem R.rJ = j := (A2.reg hR).2.trans hJ
  have hu2 : c2.mem (R.s + 1) = u := by rw [m2, Function.update_self]
  have hy2 : c2.mem (R.s + 2) = y := by
    rw [m2, Function.update_of_ne (show R.s + 2 ≠ R.s + 1 by omega),
      Function.update_of_ne (show R.s + 2 ≠ R.s + 4 by omega), m1,
      Function.update_of_ne (show R.s + 2 ≠ R.s + 1 by omega),
      Function.update_of_ne (show R.s + 2 ≠ R.s by omega), m0, Function.update_self, hag]
  obtain ⟨m3, k3, cost3⟩ := execs_faR hR ω (R.s + 1) (by omega) (by omega) c2 hK2 hJ2
  set g1 := execs (faRCode R (R.s + 1)) ω c2 with hg1
  rw [hu2] at m3 cost3
  have hwu : wordLen (u : ℤ) = wordLen x := wordLen_natAbs x
  rw [hwu] at cost3
  have A3 : Agree R K j c.mem g1.mem cq.mem := by
    rw [m3]; exact (A2.scr hs5 (by omega) _).scr hs5 (by omega) _
  have hfa : g1.mem (R.s + 1) = (frameAddr K j u : ℤ) := by
    rw [m3, Function.update_self, frameAddr_cast]
  have hy3 : g1.mem (R.s + 2) = y := by
    rw [m3, Function.update_of_ne (show R.s + 2 ≠ R.s + 1 by omega),
      Function.update_of_ne (show R.s + 2 ≠ R.s + 3 by omega), hy2]
  have e3eq : execs (faRCode R (R.s + 1) ++ [Instr.store (R.s + 1) (R.s + 2)]) ω c2 =
      exec (Instr.store (R.s + 1) (R.s + 2)) ω g1 := by
    rw [execs_append]; rfl
  have hq : exec (.store a s') blankTape cq =
      cq.write u y (1 + adrLen a + adrLen s' + wordLen x + wordLen y) := rfl
  unfold ChunkPost; dsimp only; rw [e3eq, hq]
  simp only [exec, Config.write, hfa, hy3, Int.natAbs_natCast]
  refine ⟨?_, ?_, ?_⟩
  · rw [k3, k2, k1, k0]
  · exact A3.frame hK0 u _
  · have wfa := wordLen_frameAddr_le (R := R) (K := K) (j := j) u
    rw [← frameAddr_cast] at wfa
    have hau : adrLen u = wordLen x := wordLen_natAbs x
    rw [hau] at wfa
    rw [hag] at cost0
    rw [A0'.1] at cost1
    have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
    have a1 := R.as_le (K := K) (j := j) (r := R.s + 1) (by omega)
    have a2 := R.as_le (K := K) (j := j) (r := R.s + 2) (by omega)
    have a4 := R.as_le (K := K) (j := j) (r := R.s + 4) (by omega)
    have f1' : wordLen x * 1 ≤ wordLen x * R.W K j := Nat.mul_le_mul_left _ hW
    have f2' : wordLen y * 1 ≤ wordLen y * R.W K j := Nat.mul_le_mul_left _ hW
    have f3' : adrLen s' * 1 ≤ adrLen s' * R.W K j := Nat.mul_le_mul_left _ hW
    have f4' : adrLen a * 1 ≤ adrLen a * R.W K j := Nat.mul_le_mul_left _ hW
    linarith

/-- The operand fetch of a conditional jump `jumpPos c t`: `s+1 := frame cell c`. -/
theorem spec_fetch (cc : ℕ) (cq : Config) :
    Spec ω (Block.straight (vaddrCode R cc ++ [Instr.load (R.s + 1) R.s])) (ChunkPre R K j cq)
      (fun c c' => c'.coins = c.coins ∧ Agree R K j c.mem c'.mem cq.mem ∧
        c'.mem (R.s + 1) = cq.mem cc ∧
        c'.cost ≤ c.cost + 30 * (adrLen cc + wordLen (cq.mem cc)) * R.W K j) := by
  have hs5 : R.s + 5 ≤ K := hR.2.2.1
  refine (spec_straight ω _ (by simp [vaddrCode, Instr.NonJump])).conseq
    (fun _ _ _ => trivial) ?_
  intro c c' _ _ ⟨hK, hJ, hag⟩ hc'
  subst hc'
  obtain ⟨m1, k1, cost1⟩ := execs_vload hR ω cc (R.s + 1) (by omega) c hK hJ
  rw [hag] at cost1
  refine ⟨k1, ?_, ?_, cost1⟩
  · rw [m1]; exact ((agree_refl hag).scr hs5 (by omega) _).scr hs5 (by omega) _
  · dsimp only; rw [m1, Function.update_self, hag]

end Chunks

/-! ## Layout of the simulation block -/

/-- Location, in the simulation block based at `b`, of program point `u` of `Q` (`n = Q.length`);
every point past the end of `Q` is sent to the exit `b + 20 n`. -/
def simTgt (b n u : ℕ) : ℕ := b + 20 * min u n

/-- The jumps closing the chunk of instruction `i` at position `t`. -/
def chunkTail (R : SimRegs) (b n t : ℕ) (i : Instr) : List Instr :=
  match i with
  | .jump u => [Instr.jump (simTgt b n u)]
  | .jumpPos _ u => [Instr.jumpPos (R.s + 1) (simTgt b n u), Instr.jump (b + 20 * (t + 1))]
  | _ => [Instr.jump (b + 20 * (t + 1))]

theorem chunkTail_length_le (R : SimRegs) (b n t : ℕ) (i : Instr) :
    (chunkTail R b n t i).length ≤ 2 := by
  cases i <;> simp [chunkTail]

/-- The 20 instructions simulating instruction `i` at position `t` (padded with dead jumps). -/
def chunkCode (R : SimRegs) (b n t : ℕ) (i : Instr) : List Instr :=
  ((chunkBlock R i).code (b + 20 * t) ++ chunkTail R b n t i) ++
    List.replicate (20 - ((chunkBlock R i).len + (chunkTail R b n t i).length)) (Instr.jump 0)

theorem chunkCode_length (R : SimRegs) (b n t : ℕ) (i : Instr) :
    (chunkCode R b n t i).length = 20 := by
  have h1 := chunkBlock_len_le R i
  have h2 := chunkTail_length_le R b n t i
  simp only [chunkCode, List.length_append, List.length_replicate, Block.code_len]
  omega

/-- The code of the simulation of `Q` based at `b`. -/
def simCode (R : SimRegs) (Q : Program) (b : ℕ) : List Instr :=
  (List.range Q.length).flatMap fun t => chunkCode R b Q.length t (Q.getD t (Instr.jump 0))

theorem length_flatMap_range {α : Type} (f : ℕ → List α) (m : ℕ) (hf : ∀ t, (f t).length = m)
    (n : ℕ) : ((List.range n).flatMap f).length = m * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]; ring

theorem getElem?_flatMap_range {α : Type} (f : ℕ → List α) (m : ℕ)
    (hf : ∀ t, (f t).length = m) (n t k : ℕ) (ht : t < n) (hk : k < m) :
    ((List.range n).flatMap f)[m * t + k]? = (f t)[k]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have hlen := length_flatMap_range f m hf n
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · have : m * t + k < m * n := by
        have := Nat.mul_le_mul_left m (show t + 1 ≤ n by omega)
        rw [Nat.mul_succ] at this; omega
      rw [List.getElem?_append_left (by rw [hlen]; exact this)]
      exact ih h
    · subst h
      rw [List.getElem?_append_right (by rw [hlen]; omega), hlen]
      simp

theorem simCode_length (R : SimRegs) (Q : Program) (b : ℕ) :
    (simCode R Q b).length = 20 * Q.length :=
  length_flatMap_range _ 20 (fun _ => chunkCode_length _ _ _ _ _) _

/-- The simulation block of `Q`. -/
def simBlock (R : SimRegs) (Q : Program) : Block :=
  ⟨20 * Q.length, simCode R Q, simCode_length R Q⟩

theorem simBlock_noRand (R : SimRegs) (Q : Program) : (simBlock R Q).NoRand := by
  intro b d hd
  simp only [simBlock, simCode, List.mem_flatMap, List.mem_range] at hd
  obtain ⟨t, _, ht⟩ := hd
  simp only [chunkCode, List.mem_append, List.mem_replicate] at ht
  rcases ht with (h | h) | ⟨_, h⟩
  · exact chunkBlock_noRand R _ _ d h
  · generalize Q.getD t (Instr.jump 0) = i at h
    cases i <;> simp [chunkTail] at h
  · cases h

section Layout
variable {R : SimRegs} {Q P : Program} {b : ℕ}

theorem simBlock_at (hP : CodeAt P b (simBlock R Q)) {t k : ℕ} (ht : t < Q.length)
    (hk : k < 20) :
    P[b + 20 * t + k]? = (chunkCode R b Q.length t (Q.getD t (Instr.jump 0)))[k]? := by
  have := hP (20 * t + k) (by simp only [simBlock]; omega)
  rw [← add_assoc] at this
  rw [this]
  exact getElem?_flatMap_range _ 20 (fun _ => chunkCode_length _ _ _ _ _) _ _ _ ht hk

theorem chunk_codeAt (hP : CodeAt P b (simBlock R Q)) {t : ℕ} (ht : t < Q.length) :
    CodeAt P (b + 20 * t) (chunkBlock R (Q.getD t (Instr.jump 0))) := by
  intro k hk
  have h18 := chunkBlock_len_le R (Q.getD t (Instr.jump 0))
  rw [simBlock_at hP ht (by omega)]
  generalize Q.getD t (Instr.jump 0) = i at *
  rw [chunkCode, List.getElem?_append_left (by simp only [List.length_append, Block.code_len]; omega),
    List.getElem?_append_left (by simp only [Block.code_len]; omega)]

theorem chunk_tailAt (hP : CodeAt P b (simBlock R Q)) {t r : ℕ} (ht : t < Q.length)
    (hr : r < (chunkTail R b Q.length t (Q.getD t (Instr.jump 0))).length) :
    P[b + 20 * t + (chunkBlock R (Q.getD t (Instr.jump 0))).len + r]? =
      (chunkTail R b Q.length t (Q.getD t (Instr.jump 0)))[r]? := by
  have h18 := chunkBlock_len_le R (Q.getD t (Instr.jump 0))
  have h2 := chunkTail_length_le R b Q.length t (Q.getD t (Instr.jump 0))
  rw [add_assoc, simBlock_at hP ht (by omega)]
  generalize Q.getD t (Instr.jump 0) = i at *
  rw [chunkCode, List.getElem?_append_left
    (by simp only [List.length_append, Block.code_len]; omega),
    List.getElem?_append_right (by simp only [Block.code_len]; omega)]
  simp [Block.code_len]

end Layout

theorem Config.setpc_setpc_eq {c : Config} {p : ℕ} (h : c.pc = p) :
    ({ ({ c with pc := 0 } : Config) with pc := p } : Config) = c := by
  cases c; simp_all

/-! ## One step of `Q` -/

/-- What simulating one step of `Q` from `cq` achieves, starting from `cm` and ending at `cm'`. -/
def SimStep (R : SimRegs) (K j : ℕ) (P Q : Program) (ω : ℕ → Bool) (b : ℕ) (cq cm cm' : Config) :
    Prop :=
  Reaches P ω cm cm' ∧ cm'.pc = simTgt b Q.length (step Q blankTape cq).pc ∧
    cm'.coins = cm.coins ∧ Agree R K j cm.mem cm'.mem (step Q blankTape cq).mem ∧
    cm'.cost + 200 * R.W K j * cq.cost ≤ cm.cost + 200 * R.W K j * (step Q blankTape cq).cost

section Step
variable {R : SimRegs} {K j : ℕ} (hR : R.OK K) (ω : ℕ → Bool) {Q P : Program} {b : ℕ}

theorem sim_nonjump (hP : CodeAt P b (simBlock R Q)) (cq : Config) (hpc : cq.pc < Q.length)
    (i : Instr) (hi : Q.getD cq.pc (Instr.jump 0) = i)
    (hstep : step Q blankTape cq = exec i blankTape cq) (hnj : i.NonJump)
    (htail : chunkTail R b Q.length cq.pc i = [Instr.jump (b + 20 * (cq.pc + 1))])
    (hspec : Spec ω (chunkBlock R i) (ChunkPre R K j cq) (ChunkPost R K j i cq))
    (cm : Config) (hcm : cm.pc = b + 20 * cq.pc) (hpre : ChunkPre R K j cq cm) :
    ∃ cm', SimStep R K j P Q ω b cq cm cm' := by
  have hcode := chunk_codeAt hP hpc
  have htl := chunk_tailAt hP hpc (r := 0) (by rw [hi, htail]; simp)
  rw [hi] at hcode htl
  rw [htail] at htl
  simp only [List.getElem?_cons_zero, add_zero] at htl
  obtain ⟨c', _, hr, hco, hag, hcost⟩ := hspec P _ hcode { cm with pc := 0 } rfl hpre
  rw [Config.setpc_setpc_eq hcm] at hr
  refine ⟨{ c' with pc := b + 20 * (cq.pc + 1), cost := c'.cost + 1 },
    hr.trans (Reaches.single ?_), ?_, hco, ?_, ?_⟩
  · rw [step_of_get (c := { c' with pc := _ }) htl]; rfl
  · rw [hstep, exec_pc i hnj, simTgt, min_eq_left (by omega)]
  · rw [hstep]; exact hag
  · rw [hstep]; simpa using hcost

theorem sim_jump (hP : CodeAt P b (simBlock R Q)) (cq : Config) (hpc : cq.pc < Q.length)
    (u : ℕ) (hi : Q.getD cq.pc (Instr.jump 0) = Instr.jump u)
    (hstep : step Q blankTape cq = exec (Instr.jump u) blankTape cq)
    (cm : Config) (hcm : cm.pc = b + 20 * cq.pc) (hpre : ChunkPre R K j cq cm) :
    ∃ cm', SimStep R K j P Q ω b cq cm cm' := by
  have htl := chunk_tailAt hP hpc (r := 0) (by rw [hi]; simp [chunkTail])
  rw [hi] at htl
  simp only [chunkTail, chunkBlock, Block.skip, add_zero, List.getElem?_cons_zero] at htl
  refine ⟨{ cm with pc := simTgt b Q.length u, cost := cm.cost + 1 }, Reaches.single ?_, ?_, rfl,
    ?_, ?_⟩
  · rw [step_of_get (c := cm) (by rw [hcm]; exact htl)]; rfl
  · rw [hstep]; rfl
  · rw [hstep]; exact agree_refl hpre.2.2
  · rw [hstep]; simp only [exec]
    have := SimRegs.one_le_W (R := R) (K := K) (j := j)
    nlinarith

include hR in
theorem sim_jumpPos (hP : CodeAt P b (simBlock R Q)) (cq : Config) (hpc : cq.pc < Q.length)
    (cc u : ℕ) (hi : Q.getD cq.pc (Instr.jump 0) = Instr.jumpPos cc u)
    (hstep : step Q blankTape cq = exec (Instr.jumpPos cc u) blankTape cq)
    (cm : Config) (hcm : cm.pc = b + 20 * cq.pc) (hpre : ChunkPre R K j cq cm) :
    ∃ cm', SimStep R K j P Q ω b cq cm cm' := by
  have hcode := chunk_codeAt hP hpc
  have htl0 := chunk_tailAt hP hpc (r := 0) (by rw [hi]; simp [chunkTail])
  have htl1 := chunk_tailAt hP hpc (r := 1) (by rw [hi]; simp [chunkTail])
  rw [hi] at hcode htl0 htl1
  simp only [chunkTail, add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at htl0 htl1
  obtain ⟨c', _, hr, hco, hag, hv, hcost⟩ :=
    spec_fetch hR ω cc cq P _ hcode { cm with pc := 0 } rfl hpre
  rw [Config.setpc_setpc_eq hcm] at hr
  simp only [chunkBlock] at hr htl0 htl1
  set L := (Block.straight (vaddrCode R cc ++ [Instr.load (R.s + 1) R.s])).len
  set x := cq.mem cc
  have hW := SimRegs.one_le_W (R := R) (K := K) (j := j)
  have a1 := R.as_le (K := K) (j := j) (r := R.s + 1) (by omega)
  have f1 : wordLen x * 1 ≤ wordLen x * R.W K j := Nat.mul_le_mul_left _ hW
  have f2 : adrLen cc * 1 ≤ adrLen cc * R.W K j := Nat.mul_le_mul_left _ hW
  by_cases hpos : 0 < x
  · have hp : 0 < cq.mem cc := hpos
    refine ⟨{ c' with pc := simTgt b Q.length u, cost := c'.cost + (1 + adrLen (R.s + 1) + wordLen x) },
      hr.trans (Reaches.single ?_), ?_, hco, ?_, ?_⟩
    · rw [step_of_get (c := { c' with pc := _ }) htl0]; simp [exec, hv, hpos]
    · rw [hstep]; simp [exec, hp]
    · rw [hstep]; exact hag
    · rw [hstep]; simp only [exec]
      dsimp only at hcost ⊢
      nlinarith
  · have hp : ¬ 0 < cq.mem cc := hpos
    refine ⟨{ c' with pc := b + 20 * (cq.pc + 1), cost := c'.cost + (1 + adrLen (R.s + 1) + wordLen x) + 1 },
      hr.trans ((Reaches.single (c' := { c' with pc := b + 20 * cq.pc + L + 1, cost := c'.cost + (1 + adrLen (R.s + 1) + wordLen x) }) ?_).trans
        (Reaches.single ?_)), ?_, hco, ?_, ?_⟩
    · rw [step_of_get (c := { c' with pc := _ }) htl0]; simp [exec, hv, hpos]
    · rw [step_of_get (c := { c' with pc := b + 20 * cq.pc + L + 1, cost := c'.cost + (1 + adrLen (R.s + 1) + wordLen x) }) htl1]; rfl
    · rw [hstep]; simp [exec, hp, simTgt]; omega
    · rw [hstep]; exact hag
    · rw [hstep]; simp only [exec]
      dsimp only at hcost ⊢
      nlinarith

include hR in
/-- One step of a deterministic `Q` is simulated by its chunk. -/
theorem sim_step (hQ : Deterministic Q) (hP : CodeAt P b (simBlock R Q)) (cq : Config)
    (hpc : cq.pc < Q.length) (cm : Config) (hcm : cm.pc = b + 20 * cq.pc)
    (hpre : ChunkPre R K j cq cm) : ∃ cm', SimStep R K j P Q ω b cq cm cm' := by
  have hget : Q[cq.pc]? = some (Q.getD cq.pc (Instr.jump 0)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc]; rfl
  have hmem : Q.getD cq.pc (Instr.jump 0) ∈ Q := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpc]; exact List.getElem_mem hpc
  have hstep := step_of_get (ω := blankTape) hget
  generalize hi : Q.getD cq.pc (Instr.jump 0) = i at hstep hmem
  cases i with
  | const d v =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_constChunk hR ω d v cq) cm hcm hpre
  | add d a b' =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_addChunk hR ω d a b' cq) cm hcm hpre
  | sub d a b' =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_subChunk hR ω d a b' cq) cm hcm hpre
  | mul d a b' =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_mulChunk hR ω d a b' cq) cm hcm hpre
  | div d a b' =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_divChunk hR ω d a b' cq) cm hcm hpre
  | mod d a b' =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_modChunk hR ω d a b' cq) cm hcm hpre
  | load d a =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_loadChunk hR ω d a cq) cm hcm hpre
  | store a s' =>
    exact sim_nonjump ω hP cq hpc _ hi hstep trivial rfl
      (spec_storeChunk hR ω a s' cq) cm hcm hpre
  | jump u => exact sim_jump ω hP cq hpc u hi hstep cm hcm hpre
  | jumpPos cc u => exact sim_jumpPos hR ω hP cq hpc cc u hi hstep cm hcm hpre
  | rand d => exact absurd hmem (hQ d)

include hR in
/-- `t` steps of a deterministic `Q` are simulated by the block. -/
theorem sim_run (hQ : Deterministic Q) (hP : CodeAt P b (simBlock R Q)) (t : ℕ) :
    ∀ (cq cm : Config), cm.pc = simTgt b Q.length cq.pc → ChunkPre R K j cq cm →
    ∃ cm', Reaches P ω cm cm' ∧ cm'.pc = simTgt b Q.length ((step Q blankTape)^[t] cq).pc ∧
      cm'.coins = cm.coins ∧ Agree R K j cm.mem cm'.mem ((step Q blankTape)^[t] cq).mem ∧
      cm'.cost + 200 * R.W K j * cq.cost ≤
        cm.cost + 200 * R.W K j * ((step Q blankTape)^[t] cq).cost := by
  induction t with
  | zero =>
    intro cq cm hcm hpre
    exact ⟨cm, Reaches.refl _ _ _, hcm, rfl, agree_refl hpre.2.2, le_refl _⟩
  | succ t ih =>
    intro cq cm hcm hpre
    rw [Function.iterate_succ_apply]
    by_cases hpc : cq.pc < Q.length
    · have hcm' : cm.pc = b + 20 * cq.pc := by rw [hcm, simTgt, min_eq_left hpc.le]
      obtain ⟨cm1, hr1, hpc1, hco1, hag1, hcost1⟩ := sim_step hR ω hQ hP cq hpc cm hcm' hpre
      have hpre1 : ChunkPre R K j (step Q blankTape cq) cm1 :=
        ⟨(hag1.reg hR).1.trans hpre.1, (hag1.reg hR).2.trans hpre.2.1, hag1.1⟩
      obtain ⟨cm2, hr2, hpc2, hco2, hag2, hcost2⟩ := ih _ cm1 hpc1 hpre1
      exact ⟨cm2, hr1.trans hr2, hpc2, hco2.trans hco1, hag1.trans hag2, by omega⟩
    · rw [step_of_halted (show Halted Q cq from by unfold Halted; omega)]
      exact ih cq cm hcm hpre

include hR in
/-- **Black-box simulation.** If frame `j` holds the memory of a configuration `cq` of a
deterministic program `Q` at program point `0`, and `Q` halts from `cq` within `t` steps, then the
simulation block exits with frame `j` holding `Q`'s final memory, every non-scratch cell outside
frame `j` unchanged, no coins used, and cost at most `200 W` times the cost charged to `Q`. -/
theorem spec_simBlock (hQ : Deterministic Q) (cq : Config) (hq0 : cq.pc = 0) (t : ℕ)
    (hhalt : Halted Q ((step Q blankTape)^[t] cq)) :
    Spec ω (simBlock R Q) (ChunkPre R K j cq) (fun c c' => c'.coins = c.coins ∧
      Agree R K j c.mem c'.mem ((step Q blankTape)^[t] cq).mem ∧
      c'.cost + 200 * R.W K j * cq.cost ≤
        c.cost + 200 * R.W K j * ((step Q blankTape)^[t] cq).cost) := by
  intro P b hP c _ hpre
  obtain ⟨cm', hr, hpc, hco, hag, hcost⟩ :=
    sim_run hR ω hQ hP t cq { c with pc := b } (by simp [simTgt, hq0]) hpre
  refine ⟨{ cm' with pc := 0 }, rfl, ?_, hco, hag, hcost⟩
  have : b + (simBlock R Q).len = cm'.pc := by
    rw [hpc, simTgt, min_eq_right hhalt]; rfl
  rw [this]; exact hr

include hR in
/-- **`callQ`.** Running a deterministic program `Q` with output `out` and cost at most `T` on
input `inp` stored (as an initial memory) in frame `j`: afterwards frame `j` holds a memory `qm`
whose output is `out`, every non-scratch cell outside frame `j` is unchanged, and the cost is at
most `200 W T` more. -/
theorem spec_callQ (hQ : Deterministic Q) {inp out : List ℤ} {T : ℝ}
    (ho : Outputs Q blankTape inp out) (hc : CostWithin Q blankTape inp T) :
    Spec ω (simBlock R Q)
      (fun c => c.mem R.rK = K ∧ c.mem R.rJ = j ∧ ∀ n, c.mem (frameAddr K j n) = initMem inp n)
      (fun c c' => c'.coins = c.coins ∧
        (∃ qm : ℕ → ℤ, Agree R K j c.mem c'.mem qm ∧ outputOf ⟨0, qm, 0, 0⟩ = out) ∧
        (c'.cost : ℝ) ≤ c.cost + 200 * R.W K j * T) := by
  obtain ⟨t, hhalt, hout, hcost⟩ := outputs_costWithin ho hc
  refine (spec_simBlock hR ω hQ (initConfig inp) rfl t hhalt).conseq (fun c _ h => h) ?_
  intro c c' _ _ _ ⟨hco, hag, hcost'⟩
  refine ⟨hco, ⟨_, hag, hout⟩, ?_⟩
  have h0 : (initConfig inp).cost = 0 := rfl
  rw [h0, mul_zero, add_zero] at hcost'
  have hW : (0 : ℝ) ≤ 200 * R.W K j := by positivity
  have h1 : ((c'.cost : ℕ) : ℝ) ≤ c.cost + 200 * R.W K j * (runFor Q blankTape inp t).cost := by
    exact_mod_cast hcost'
  calc (c'.cost : ℝ) ≤ c.cost + 200 * R.W K j * (runFor Q blankTape inp t).cost := h1
    _ ≤ c.cost + 200 * R.W K j * T := by gcongr

end Step

/-- Reading an output off a memory. -/
theorem outputOf_cells {qm : ℕ → ℤ} {out : List ℤ} (h : outputOf ⟨0, qm, 0, 0⟩ = out) :
    (qm 0).toNat = out.length ∧ ∀ i (hi : i < out.length), qm (i + 1) = out[i] := by
  subst h
  refine ⟨by simp [outputOf], fun i hi => ?_⟩
  simp [outputOf]

end SubsetSumPartialMatch.SubsetSum


