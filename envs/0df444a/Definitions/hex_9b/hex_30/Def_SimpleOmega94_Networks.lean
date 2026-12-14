-- Prove2me | Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
-- name    : SimpleOmega94_Networks
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-14T09:15:02.598663+00:00
-- url     : https://prove2.me/theorems/9b3036c6-1eb2-5acf-b200-3e2106fd21a2
-- title:
--   Boolean-wire tensor networks, routing/sorting tensors, and word-RAM
-- statement:
--   Core definitions for Sections 6--8: finite Boolean-wire multigraph tensor networks over a field $K$ (`TensorNet`), trivalent network volume $\operatorname{vol}_K(U)$, tensor powers $U^{\otimes j}$, routing and stable-sorting indicators $\mathrm{Tag}(h, w)$ and $\mathrm{Sort}(h, \ell_{\mathrm{key}}, v)$, XOR-shifted masked networks on $2^\mu$ blocks (`MaskedNet`), and a concrete nondeterministic $w$-bit word-RAM (`RAMProgram`, `ramAcceptCount`) tracking accepting paths modulo $p$.
-- source:
--   Self-contained proof of omega = 9/4, Sections 6, 7, and 8

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Lattice.Nat

set_option autoImplicit false

/-! # Tensor networks, routing/sorting tensors, and nondeterministic word-RAM

Lightweight foundational definitions for Sections 6, 7, and 8 of the self-contained
proof of `ω = 9/4`:
- `TensorNet K nExt`: finite Boolean-wire multigraph tensor network over `K` with
  `nExt` external boundary bits, evaluation `eval`, `size`, `isTrivalent`, and `netVol`.
- `tensorPowFun`, `tagFun`, `sortFun`: tensor powers, `Tag(h, w)`, and `Sort(h, ℓ_key, v)`.
- `MaskedNet`: XOR-shifted masked networks on `2^μ` blocks (Section 7.2).
- `WordRAM`: concrete nondeterministic `w`-bit word-RAM with exact step-bounded
  acceptance count mod `p` (`ramAcceptCount`). -/

noncomputable section

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-! ## Finite Boolean-wire tensor networks -/

/-- A finite Boolean-wire multigraph tensor network over `K` with `nExt` external bits.
Every internal edge touches at most 2 vertex ports, and every external boundary bit
touches at most 1 vertex port. -/
structure TensorNet (K : Type) [Field K] (nExt : ℕ) where
  numVerts : ℕ
  numIntEdges : ℕ
  deg : Fin numVerts → ℕ
  wire : ∀ v : Fin numVerts, Fin (deg v) → Fin numIntEdges ⊕ Fin nExt
  int_deg_le_two : ∀ e : Fin numIntEdges,
    (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
      wire vp.1 vp.2 = Sum.inl e).card ≤ 2
  ext_deg_le_one : ∀ b : Fin nExt,
    (Finset.univ.filter fun vp : Σ v : Fin numVerts, Fin (deg v) =>
      wire vp.1 vp.2 = Sum.inr b).card ≤ 1
  table : ∀ v : Fin numVerts, (Fin (deg v) → Bool) → K

namespace TensorNet

variable {K : Type} [Field K] {nExt : ℕ}

/-- Value of a tensor network `N` at boundary assignment `x : Fin nExt → Bool`. -/
def eval (N : TensorNet K nExt) (x : Fin nExt → Bool) : K :=
  ∑ assign : Fin N.numIntEdges → Bool,
    ∏ v : Fin N.numVerts,
      N.table v (fun p => Sum.elim assign x (N.wire v p))

/-- Network size `|V| + |E|` (vertices plus internal and external edges). -/
def size (N : TensorNet K nExt) : ℕ :=
  N.numVerts + N.numIntEdges + nExt

/-- A network is trivalent if every vertex has degree at most `3`. -/
def isTrivalent (N : TensorNet K nExt) : Prop :=
  ∀ v : Fin N.numVerts, N.deg v ≤ 3

end TensorNet

/-- Trivalent network volume `vol_K(U)`: minimum size of a trivalent `K`-network
computing `U : (Fin nExt → Bool) → K`. -/
def netVol (K : Type) [Field K] {nExt : ℕ} (U : (Fin nExt → Bool) → K) : ℕ :=
  sInf { s : ℕ | ∃ N : TensorNet K nExt, N.isTrivalent ∧ N.eval = U ∧ N.size = s }

/-- `j`-fold tensor power `U^{⊗ j}` of a Boolean-indexed tensor `U : (Fin n → Bool) → K`. -/
def tensorPowFun {K : Type} [Field K] {n : ℕ} (j : ℕ)
    (U : (Fin n → Bool) → K) : (Fin (j * n) → Bool) → K :=
  fun x => ∏ r : Fin j, U (fun i : Fin n => x (finProdFinEquiv (r, i)))

/-! ## `Tag(h, w)` and `Sort(h, ℓ_key, v)` tensors -/

/-- Interpret a little-endian bit vector `Fin m → Bool` as a natural number `< 2^m`. -/
def bitsToNat {m : ℕ} (b : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if b i then 2 ^ i.1 else 0

lemma bitsToNat_lt {m : ℕ} (b : Fin m → Bool) : bitsToNat b < 2 ^ m := by
  induction m with
  | zero => simp [bitsToNat]
  | succ m ih =>
    unfold bitsToNat
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin m, if b i.castSucc then 2 ^ (i.castSucc : Fin (m + 1)).1 else 0) < 2 ^ m :=
      ih (fun i => b i.castSucc)
    have h2 : (if b (Fin.last m) then 2 ^ (Fin.last m : Fin (m + 1)).1 else 0) ≤ 2 ^ m := by
      split_ifs <;> simp
    rw [pow_succ]; omega

/-- Routing indicator `Tag(h, w)` on `N = 2^h` records `(j_i, x_i) ∈ {0,1}^h × {0,1}^w`
and `N` targets `y_j ∈ {0,1}^w` (encoded as `2^h * (h + 2*w)` bits): equals `1` iff
`i ↦ j_i` is a bijection on `Fin (2^h)` and `y_{j_i} = x_i` for all `i`. -/
def tagFun (K : Type) [Field K] (h w : ℕ) : (Fin (2 ^ h * (h + 2 * w)) → Bool) → K :=
  fun input =>
    let tag (i : Fin (2 ^ h)) : Fin (2 ^ h) :=
      ⟨bitsToNat (fun b : Fin h => input (finProdFinEquiv (i, ⟨b.1, by omega⟩))),
        bitsToNat_lt _⟩
    let srcPay (i : Fin (2 ^ h)) (b : Fin w) : Bool :=
      input (finProdFinEquiv (i, ⟨h + b.1, by omega⟩))
    let dstPay (j : Fin (2 ^ h)) (b : Fin w) : Bool :=
      input (finProdFinEquiv (j, ⟨h + w + b.1, by omega⟩))
    if Function.Bijective tag ∧ ∀ i : Fin (2 ^ h), dstPay (tag i) = srcPay i then 1 else 0

/-- Stable sorting indicator `Sort(h, ℓ_key, v)` on `N = 2^h` input records and `N` output
records in `{0,1}^{ℓ_key + v}` (encoded as `2^h * (2 * (ℓ_key + v))` bits). -/
def sortFun (K : Type) [Field K] (h lkey v : ℕ) :
    (Fin (2 ^ h * (2 * (lkey + v))) → Bool) → K :=
  fun input =>
    let inRec (i : Fin (2 ^ h)) (b : Fin (lkey + v)) : Bool :=
      input (finProdFinEquiv (i, ⟨b.1, by omega⟩))
    let outRec (i : Fin (2 ^ h)) (b : Fin (lkey + v)) : Bool :=
      input (finProdFinEquiv (i, ⟨lkey + v + b.1, by omega⟩))
    let outKey (i : Fin (2 ^ h)) : ℕ :=
      bitsToNat (fun b : Fin lkey => outRec i ⟨b.1, by omega⟩)
    if ∃ π : Fin (2 ^ h) ≃ Fin (2 ^ h),
        (∀ i, outRec i = inRec (π i)) ∧
        (∀ i j : Fin (2 ^ h), i < j →
          outKey i < outKey j ∨ (outKey i = outKey j ∧ π i < π j)) then 1 else 0

/-! ## XOR-shifted masked networks (Section 7.2) -/

/-- A closed XOR-shifted masked network over `K` on `2^μ` blocks `x : Fin μ → Bool`
over a directed host multigraph on `H` positions with bundle widths and XOR shifts `τ_e`. -/
structure MaskedNet (K : Type) [Field K] where
  mu : ℕ
  numPos : ℕ
  numEdges : ℕ
  src : Fin numEdges → Fin numPos
  dst : Fin numEdges → Fin numPos
  shift : Fin numEdges → (Fin mu → Bool)
  width : Fin numEdges → ℕ
  /-- Local table at `(pos, block)` reading all incident edge bundles (incoming & outgoing). -/
  localDeg : Fin numPos → ℕ
  localPort : ∀ v : Fin numPos, Fin (localDeg v) → Σ e : Fin numEdges, Fin (width e) × Bool
  localPort_valid : ∀ v p,
    let info := localPort v p
    (info.2.2 = false → src info.1 = v) ∧ (info.2.2 = true → dst info.1 = v)
  table : ∀ v : Fin numPos, (Fin mu → Bool) → (Fin (localDeg v) → Bool) → K

/-- Total active wire width `X` of a masked network (sum of bundle widths × `2^μ`). -/
def MaskedNet.totalWidth {K : Type} [Field K] (M : MaskedNet K) : ℕ :=
  2 ^ M.mu * ∑ e : Fin M.numEdges, M.width e

/-- Clean scalar value of a closed masked network using dependent assignment `(e, x, b) ↦ Bool`. -/
def MaskedNet.value {K : Type} [Field K] (M : MaskedNet K) : K :=
  ∑ assign : (e : Fin M.numEdges) → (Fin M.mu → Bool) → Fin (M.width e) → Bool,
    ∏ v : Fin M.numPos, ∏ x : Fin M.mu → Bool,
      M.table v x fun p =>
        let info := M.localPort v p
        let bx : Fin M.mu → Bool :=
          if info.2.2 then fun k => xor (x k) (M.shift info.1 k) else x
        assign info.1 bx info.2.1

/-! ## Concrete nondeterministic `w`-bit word-RAM (Section 8) -/

/-- Minimal Turing-complete instruction set for a nondeterministic `w`-bit word-RAM
with 8 registers (`Fin 8`) and random-access memory `ℕ → BitVec w`. -/
inductive RAMInstr : Type
  | loadImm (dst : Fin 8) (val : ℕ)
  | loadMem (dst addr : Fin 8)
  | storeMem (addr src : Fin 8)
  | add (dst a b : Fin 8)
  | sub (dst a b : Fin 8)
  | xor (dst a b : Fin 8)
  | shl (dst a b : Fin 8)
  | shr (dst a b : Fin 8)
  | branchLt (a b : Fin 8) (target : ℕ)
  | guessBit (dst : Fin 8)
  | haltAccept
  | haltReject
  deriving DecidableEq, Repr

/-- A word-RAM program is a finite list of instructions. -/
abbrev RAMProgram := List RAMInstr

/-- Machine configuration of a `w`-bit word-RAM. -/
structure RAMState (w : ℕ) where
  pc : ℕ
  regs : Fin 8 → BitVec w
  mem : ℕ → BitVec w
  halted : Bool
  accepted : Bool

/-- Initial configuration with memory tape `D : ℕ → BitVec w` and zeroed registers. -/
def RAMState.init (w : ℕ) (D : ℕ → BitVec w) : RAMState w where
  pc := 0
  regs := fun _ => 0
  mem := D
  halted := false
  accepted := false

/-- Single step of a `w`-bit word-RAM consuming one nondeterministic bit `coin`.
Returns `(nextState, coinUsed)` so non-guess steps require `coin = false` for canonical counting. -/
def ramStep {w : ℕ} (prog : RAMProgram) (st : RAMState w) (coin : Bool) : RAMState w × Bool :=
  if st.halted then (st, false)
  else
    match prog[st.pc]? with
    | none => ({ st with halted := true, accepted := false }, false)
    | some instr =>
      match instr with
      | .loadImm d val =>
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d (BitVec.ofNat w val) }, false)
      | .loadMem d a =>
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d (st.mem (st.regs a).toNat) }, false)
      | .storeMem a s =>
        ({ st with pc := st.pc + 1, mem := Function.update st.mem (st.regs a).toNat (st.regs s) }, false)
      | .add d a b =>
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a + st.regs b) }, false)
      | .sub d a b =>
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a - st.regs b) }, false)
      | .xor d a b =>
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a ^^^ st.regs b) }, false)
      | .shl d a b =>
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a <<< (st.regs b).toNat) }, false)
      | .shr d a b =>
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d (st.regs a >>> (st.regs b).toNat) }, false)
      | .branchLt a b tgt =>
        let nextPc := if (st.regs a).toNat < (st.regs b).toNat then tgt else st.pc + 1
        ({ st with pc := nextPc }, false)
      | .guessBit d =>
        let v : BitVec w := if coin then BitVec.ofNat w 1 else 0
        ({ st with pc := st.pc + 1, regs := Function.update st.regs d v }, true)
      | .haltAccept =>
        ({ st with halted := true, accepted := true }, false)
      | .haltReject =>
        ({ st with halted := true, accepted := false }, false)

/-- Execute `prog` for `T` steps along coin sequence `coins : Fin T → Bool`.
Returns `(finalState, canonicalCoins)` where `canonicalCoins = true` iff `coins t = false`
on every step `t` that does not execute `guessBit`. -/
def ramRun {w : ℕ} (prog : RAMProgram) (D : ℕ → BitVec w) :
    (T : ℕ) → (Fin T → Bool) → RAMState w × Bool
  | 0, _ => (RAMState.init w D, true)
  | T + 1, coins =>
    let (st, ok) := ramRun prog D T (fun i => coins i.castSucc)
    let c := coins (Fin.last T)
    let (st', used) := ramStep prog st c
    (st', ok && (used || !c))

/-- Indicator of canonical accepting paths of length `≤ T`. -/
def ramAccepts {w : ℕ} (prog : RAMProgram) (T : ℕ) (D : ℕ → BitVec w)
    (coins : Fin T → Bool) : Bool :=
  let (st, ok) := ramRun prog D T coins
  ok && st.halted && st.accepted

/-- Number of accepting paths of `prog` within `T` steps, modulo prime `p`. -/
def ramAcceptCount (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram) (T : ℕ)
    (D : ℕ → BitVec w) : ZMod p :=
  ∑ coins : Fin T → Bool, if ramAccepts prog T D coins then (1 : ZMod p) else 0

end SimpleOmega94


