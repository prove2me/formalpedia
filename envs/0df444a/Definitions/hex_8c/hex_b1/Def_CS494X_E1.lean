-- Prove2me | Definitions.hex_8c.hex_b1.Def_CS494X_E1
-- name    : CS494X_E1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:30:09.25596+00:00
-- url     : https://prove2.me/theorems/8cb15063-3f66-53e9-a13b-39c988717416
-- title:
--   Catalytic sorting machine library, part E1
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_da.hex_5a.Def_CS494X_A1
import Definitions.hex_6e.hex_7c.Def_CS494X_V1

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting
def Desc (x : List Bool) (W S : ℕ) (Inv : St → Prop) (p : Prog) (pre : St → Prop)
    (post : St → St → Prop) (cD : ℕ) : Prop :=
  Spec x W S p (fun st => Inv st ∧ pre st ∧ ∀ i, st.w i < 2 ^ W)
    (fun st st' => post st st' ∧ (∀ i : Wd, (i.val < 43 ∨ 64 ≤ i.val) → st'.w i = st.w i) ∧
      st'.da = st.da ∧ st'.dirty = st.dirty ∧ st'.stk = st.stk ∧ ∀ i, st'.w i < 2 ^ W)
    (fun _ => cD)
def selCode : Sel → ℕ
  | .al => 0
  | .sum => 1
  | .lane _ => 2
def selLane : Sel → ℕ
  | .lane t => t
  | _ => 0
structure OutMap where
  act : ℕ → Bool
  a : ℕ → ℕ
  lo : ℕ → ℕ
  hi : ℕ → ℕ
structure PureHyp (W : ℕ) (C : VC) (iv : ℕ → ℕ → Bool) (om : OutMap) (y : List Bool)
    (hp : ℕ → ℕ → ℕ) (LS HP κ base : ℕ) : Prop where
  F_eq : C.F = W
  wf : C.WF
  size_le : ∀ ℓ, ℓ ≤ C.depth → C.size ℓ ≤ 2 ^ LS
  hp_le : ∀ ℓ i, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → C.vec ℓ i = false →
    hp ℓ i + C.md ℓ i ≤ HP
  hp_disj : ∀ ℓ i ℓ' i' v v', 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → C.vec ℓ i = false →
    1 ≤ ℓ' → ℓ' ≤ C.depth → i' < C.size ℓ' → C.vec ℓ' i' = false → v < C.md ℓ i →
    v' < C.md ℓ' i' → hp ℓ i + v = hp ℓ' i' + v' → ℓ = ℓ' ∧ i = i'
  md_dvdW : ∀ ℓ i, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → C.md ℓ i ∣ 2 ^ W
  md_dvdV : ∀ ℓ i k, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → k < C.fanin ℓ i →
    C.vec (ℓ - 1) (C.src ℓ i k) = true → C.md ℓ i ∣ 2 ^ κ
  κ_le : 1 ≤ κ ∧ κ ≤ W
  vec_md : ∀ ℓ i, 1 ≤ ℓ → ℓ ≤ C.depth → i < C.size ℓ → C.vec ℓ i = true → C.md ℓ i ≤ 4
  out_lanes : ∀ i, i < C.size C.depth → om.act i = true →
    om.lo i ≤ om.hi i ∧ om.hi i ≤ C.lanes C.depth i ∧ om.a i + (om.hi i - om.lo i) ≤ y.length
  out_val : ∀ i s, i < C.size C.depth → om.act i = true → om.lo i ≤ s → s < om.hi i →
    y.getD (om.a i + (s - om.lo i)) false = C.valAt iv C.depth i s
  out_cover : ∀ o, o < y.length → ∃ i s, i < C.size C.depth ∧ om.act i = true ∧ om.lo i ≤ s ∧
    s < om.hi i ∧ om.a i + (s - om.lo i) = o
  out_inj : ∀ i s i' s', i < C.size C.depth → om.act i = true → om.lo i ≤ s → s < om.hi i →
    i' < C.size C.depth → om.act i' = true → om.lo i' ≤ s' → s' < om.hi i' →
    om.a i + (s - om.lo i) = om.a i' + (s' - om.lo i') → i = i' ∧ s = s'
  base_ge : y.length ≤ base
structure EvalHyp (x : List Bool) (W S : ℕ) (Inv : St → Prop) (C : VC) (iv : ℕ → ℕ → Bool)
    (om : OutMap) (y : List Bool) (hp : ℕ → ℕ → ℕ) (LS HP κ base : ℕ) (cD : ℕ)
    (dSize dNode dEdge dIn dOut : Prog) : Prop where
  pure : PureHyp W C iv om y hp LS HP κ base
  inv_stable : ∀ st st' : St, (∀ i : Wd, i.val < 40 → st'.w i = st.w i) →
    st'.dirty.length = st.dirty.length → Inv st → Inv st'
  dSize : Desc x W S Inv dSize (fun st => st.w 40 ≤ C.depth)
    (fun st st' => st'.w 43 = C.size (st.w 40)) cD
  dNode : Desc x W S Inv dNode (fun st => st.w 40 ≤ C.depth ∧ st.w 41 < C.size (st.w 40))
    (fun st st' => st'.w 43 = (C.vec (st.w 40) (st.w 41)).toNat ∧
      (1 ≤ st.w 40 → st'.w 44 = C.fanin (st.w 40) (st.w 41) ∧
        st'.w 45 = C.md (st.w 40) (st.w 41) ∧ st'.w 46 = C.ex (st.w 40) (st.w 41) ∧
        st'.w 47 = (C.pol (st.w 40) (st.w 41)).toNat ∧
        (C.vec (st.w 40) (st.w 41) = false → st'.w 48 = hp (st.w 40) (st.w 41)))) cD
  dEdge : Desc x W S Inv dEdge (fun st => 1 ≤ st.w 40 ∧ st.w 40 ≤ C.depth ∧
      st.w 41 < C.size (st.w 40) ∧ st.w 42 < C.fanin (st.w 40) (st.w 41))
    (fun st st' => st'.w 43 = C.src (st.w 40) (st.w 41) (st.w 42) ∧
      st'.w 44 = selCode (C.sel (st.w 40) (st.w 41) (st.w 42)) ∧
      st'.w 45 = selLane (C.sel (st.w 40) (st.w 41) (st.w 42))) cD
  dIn : Desc x W S Inv dIn (fun st => st.w 41 < C.size 0)
    (fun st st' => st'.w 43 = ∑ s ∈ Finset.range (C.lanes 0 (st.w 41)),
      (iv (st.w 41) s).toNat * 2 ^ s) cD
  dOut : Desc x W S Inv dOut (fun st => st.w 41 < C.size C.depth)
    (fun st st' => st'.w 43 = (om.act (st.w 41)).toNat ∧ st'.w 44 = om.a (st.w 41) ∧
      st'.w 45 = om.lo (st.w 41) ∧ st'.w 46 = om.hi (st.w 41)) cD
def evalSpace (W D LS HP κ : ℕ) : ℕ :=
  2 ^ (Nat.log 2 W + 1) * (16 * κ * 2 ^ LS * (D + 1) + HP) + 8 * W
def levelWork (C : VC) (ℓ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (C.size ℓ), (1 + C.fanin ℓ i + if C.vec ℓ i then C.md ℓ i else 0)
def evalCost (W S D κ E cD : ℕ) : ℕ :=
  10 ^ 6 * 2 ^ (D + 2) * (D + 1) * (E + 1) *
    (cD + (κ + 1) * (Nat.log 2 W + 1) ^ 2 * opCost W S)
end CS494S
end


