-- Prove2me | Definitions.hex_01.hex_92.Def_CVQC_CCZ_e0dacab20d
-- name    : CVQC_CCZ_e0dacab20d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T08:05:12.289247+00:00
-- url     : https://prove2.me/theorems/019289ee-91e0-5155-95d8-e376766a13a2
-- title:
--   CCZ Original Forest Hidden State
-- statement:
--   - **CCZ Original Forest Hidden State.** The exact clear-state calculation in a visible cell uses the canonical literal fields of the selected physical chart.
--   - **CCZ Original Forest Target Pads.** The uniform terminal occupied pad table agrees with every actual initialized, fresh, and retained CCZ pad read by the original target on its completed boundary witness.
--   - **CCZ Original Forest High Order.** The sum over current original order bits of positive selected readers of one fixed ciphertext cell is bounded by its unselected trace read. The outside and clear columns are held fixed.
--   - **CCZ Original Forest High Readout.** The first-high contribution of a fixed original raw and Pauli cell, summed over its authentic next pads, is bounded by the same literal placed charge as the retained low cells.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestTargetPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestTargetPads.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHighOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHighOrder.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHighReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHighReadout.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHighOrderMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHighOrderMean.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestVisibleBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestVisibleBudget.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestOrderWindow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestOrderWindow.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHighPrefixBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHighPrefixBudget.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestOutsideOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestOutsideOrder.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestStartGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestStartGeometry.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHighBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHighBudget.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHighCellAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHighCellAverage.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestOutsideTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestOutsideTransport.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHighIntegration](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHighIntegration.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_4f.hex_84.Def_CVQC_CCZ_44046a5aa7
import Definitions.hex_24.hex_e0.Def_CVQC_CCZ_82667fa513
import Definitions.hex_fb.hex_77.Def_CVQC_CCZ_5a6ec44e83
import Definitions.hex_ac.hex_0e.Def_CVQC_TargetCircuit_740e3ff6f5
import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8
import Definitions.hex_55.hex_6a.Def_CVQC_TargetCircuit_2fc56cd748
import Definitions.hex_98.hex_5f.Def_CVQC_CCZ_e2371ec910
import Definitions.hex_97.hex_34.Def_CVQC_CCZ_b329ca97cd
import Definitions.hex_05.hex_a4.Def_CVQC_Protocol_72fbdd92c0
import Definitions.hex_e5.hex_7c.Def_CVQC_TargetCircuit_bc821ddf8b
import Definitions.hex_48.hex_0d.Def_CVQC_CCZ_03dba686b0


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenState


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate1_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate1_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate1_Roots R → Fin (14^depth) → Bool
private abbrev cvqcPrivate1_Clear {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :=
  cvqcPrivate1_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate1_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate1_Order := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate1_UseLabels := Fin 14 → UseDecodedRecord
private abbrev cvqcPrivate1_Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient : ℕ} {R : NativeCCZRun v depth ambient} {P : Prover}

/-- The exact clear-state calculation in a visible cell uses the
canonical literal fields of the selected physical chart. -/
def originalCCZForestVisibleFieldsAt
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (k : ℕ) (address : cvqcPrivate1_Roots R × CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    NativePacketPathFields P.n :=
  let (j,node) := address
  let member := currentMember R state.member j node cell.2.1
  let clock := start+k*cvqcPrivate1_Rounds
  let Q := (R.rootAt j).layout
  let command := Q.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap
  NativePacketPathFields.adaptive P command clock cvqcPrivate1_Rounds cell.1 state.prior

def originalCCZForestVisibleFields
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (cell : OriginalCCZVisibleCell v P start k) :
    NativePacketPathFields P.n :=
  originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (R.literalForestNodeEquiv.symm ⟨k,hk⟩) state cell

theorem originalCCZForestVisibleFields_at
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P)
    (cell : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let hk := (R.literalForestNodeEquiv (j,node)).isLt
    originalCCZForestVisibleFields split tracks start gates reports cap k hk state cell =
      originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (j,node) state cell := by
  intro k hk
  exact congrArg (fun address => originalCCZForestVisibleFieldsAt split tracks start gates reports cap k address state cell)
    (R.literalForestNodeEquiv.symm_apply_apply (j,node))

variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : cvqcPrivate1_Leaf R)
variable (initial : R.OriginalCCZForestVisibleState P)

private abbrev cvqcPrivate1_state (k : ℕ) (p : cvqcPrivate1_Visible v P start k) :=
  originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
private abbrev cvqcPrivate1_fields (k : ℕ) (p : cvqcPrivate1_Visible v P start k) (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes) :=
  originalCCZForestVisibleFields split tracks start gates reports cap k hk (cvqcPrivate1_state split tracks start gates reports cap leaf initial k p) a
private abbrev cvqcPrivate1_address (k : ℕ) (hk : k < R.nodes) := R.literalForestNodeEquiv.symm ⟨k,hk⟩
private abbrev cvqcPrivate1_bad (k : ℕ) (hk : k < R.nodes) :=
  R.originalCCZNodeBadIndex leaf (cvqcPrivate1_address (R := R) k hk).1 (cvqcPrivate1_address (R := R) k hk).2
private abbrev cvqcPrivate1_raw (F : NativePacketPathFields P.n) := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)

/-- The hidden history uses the exact original dependent refinement
index at each visible reply and code. It keeps the chosen decoded
records, which determine the consumed private order. -/
def OriginalCCZForestHiddenPrefix (π : cvqcPrivate1_Code v) (H : Type) :
    (k : ℕ) → cvqcPrivate1_Visible v P start k → Type
  | 0, () => H
  | k+1, (p,a) =>
    (OriginalCCZForestHiddenPrefix π H k p) ×
      (if hk : k < R.nodes then
        let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk
        OriginalCCZNodeRefinement split tracks π cap F (cvqcPrivate1_raw (v := v) cap F) (cvqcPrivate1_bad leaf k hk)
      else Unit)

noncomputable instance (π : cvqcPrivate1_Code v) (H : Type) [Fintype H] (k : ℕ) (p : cvqcPrivate1_Visible v P start k) :
    Fintype (OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p) := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact inferInstanceAs (Fintype H)
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    haveI : Fintype (OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p) := ih p
    unfold OriginalCCZForestHiddenPrefix
    split <;> infer_instance

def originalCCZForestChosenRefinement (π : cvqcPrivate1_Code v) (H : Type) (k : ℕ) (p : cvqcPrivate1_Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a)) :
    OriginalCCZNodeRefinement split tracks π cap (cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk)
      (cvqcPrivate1_raw (v := v) cap (cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk)) (cvqcPrivate1_bad leaf k hk) :=
  cast (dif_pos hk) z.2

/-- The histories extending a fixed visible prefix consist exactly of
an earlier strict history and one current original refinement. -/
def originalCCZForestHiddenSnocEquiv (π : cvqcPrivate1_Code v) (H : Type) (k : ℕ) (p : cvqcPrivate1_Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes) :
    let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk
    OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a) ≃
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p ×
        OriginalCCZNodeRefinement split tracks π cap F (cvqcPrivate1_raw (v := v) cap F) (cvqcPrivate1_bad leaf k hk) :=
  (Equiv.refl _).prodCongr (Equiv.cast (dif_pos hk))

theorem originalCCZForestHiddenSnocEquiv_apply (π : cvqcPrivate1_Code v) (H : Type) (k : ℕ) (p : cvqcPrivate1_Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k) (hk : k < R.nodes)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a)) :
    originalCCZForestHiddenSnocEquiv split tracks start gates reports cap leaf initial π H k p a hk z =
      (z.1,originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial π H k p a hk z) := rfl

private abbrev cvqcPrivate1_fieldsAt (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (p : cvqcPrivate1_Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :=
  let k := (R.literalForestNodeEquiv (j,node)).val
  originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (j,node)
    (cvqcPrivate1_state split tracks start gates reports cap leaf initial k p) a

private theorem cvqcPrivate1_hFieldAddress (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (p : cvqcPrivate1_Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :
    let e := R.literalForestNodeEquiv (j,node)
    cvqcPrivate1_fields split tracks start gates reports cap leaf initial e.val p a e.isLt =
      cvqcPrivate1_fieldsAt split tracks start gates reports cap leaf initial j node p a :=
  originalCCZForestVisibleFields_at split tracks start gates reports cap j node
    (cvqcPrivate1_state split tracks start gates reports cap leaf initial (R.literalForestNodeEquiv (j,node)).val p) a

private theorem cvqcPrivate1_hBadAddress (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth) :
    let e := R.literalForestNodeEquiv (j,node)
    cvqcPrivate1_bad leaf e.val e.isLt = R.originalCCZNodeBadIndex leaf j node :=
  congrArg (fun x => R.originalCCZNodeBadIndex leaf x.1 x.2) (R.literalForestNodeEquiv.symm_apply_apply (j,node))

/-- Reindex the next hidden prefix by the original refinement type
at its named physical node. -/
def originalCCZForestHiddenSnocAt (π : cvqcPrivate1_Code v) (H : Type) (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (p : cvqcPrivate1_Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val) :
    let e := R.literalForestNodeEquiv (j,node)
    let F := cvqcPrivate1_fieldsAt split tracks start gates reports cap leaf initial j node p a
    OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (e.val+1) (p,a) ≃
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H e.val p ×
        OriginalCCZNodeRefinement split tracks π cap F (cvqcPrivate1_raw (v := v) cap F) (R.originalCCZNodeBadIndex leaf j node) :=
  let e := R.literalForestNodeEquiv (j,node)
  (originalCCZForestHiddenSnocEquiv split tracks start gates reports cap leaf initial π H e.val p a e.isLt).trans
    ((Equiv.refl _).prodCongr (Equiv.cast (congrArg₂
      (fun F bad => OriginalCCZNodeRefinement split tracks π cap F (cvqcPrivate1_raw (v := v) cap F) bad)
      (cvqcPrivate1_hFieldAddress split tracks start gates reports cap leaf initial j node p a) (cvqcPrivate1_hBadAddress leaf j node))))

/-- A hidden trajectory carries its unit clear forest by updating only
the current tree's newly retained parent. -/
def originalCCZForestHiddenClear (π : cvqcPrivate1_Code v) (H : Type) (base : H → cvqcPrivate1_Clear R)
    (fallback : RegisterBasis v 3 → ℂ) :
    (k : ℕ) → (p : cvqcPrivate1_Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p → cvqcPrivate1_Clear R
  | 0, (), z => base z
  | k+1, (p,a), z =>
    let prev := originalCCZForestHiddenClear π H base fallback k p z.1
    if hk : k < R.nodes then
      let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk
      let (j,node) := cvqcPrivate1_address (R := R) k hk
      let keep := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial π H k p a hk z
      let parent := originalCCZNodeRefinementParent split tracks π cap F (cvqcPrivate1_raw (v := v) cap F)
        a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (fun i => prev j (node.childSource i)) fallback keep
      Function.update prev j (Function.update (prev j) (.inr node) parent)
    else prev

theorem originalCCZForestHiddenClear_succ (π : cvqcPrivate1_Code v) (H : Type) (base : H → cvqcPrivate1_Clear R)
    (fallback : RegisterBasis v 3 → ℂ) (k : ℕ) (hk : k < R.nodes) (p : cvqcPrivate1_Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H (k+1) (p,a)) :
    let i := cvqcPrivate1_address (R := R) k hk
    let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial π H base fallback k p z.1
    let parent := originalCCZNodeRefinementParent split tracks π cap F (cvqcPrivate1_raw (v := v) cap F)
      a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (fun j => prev i.1 (i.2.childSource j)) fallback
      (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial π H k p a hk z)
    originalCCZForestHiddenClear split tracks start gates reports cap leaf initial π H base fallback (k+1) (p,a) z =
      Function.update prev i.1 (Function.update (prev i.1) (.inr i.2) parent) := by
  intro i F prev parent
  rw [originalCCZForestHiddenClear,dif_pos hk]

/-- For every admitted-length visible history the original strict
clear updates preserve normalized live columns and exact ideal
columns on the unflagged children. -/
theorem originalCCZForestHiddenClear_invariant (H : Type) (base : H → cvqcPrivate1_Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (hk : k ≤ R.nodes) (p : cvqcPrivate1_Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    R.OriginalCCZForestClearInvariant leaf k
      (originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z) := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact hBase z
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have h : k < R.nodes := hk
    let i := cvqcPrivate1_address (R := R) k h
    let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a h
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z.1
    let next := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a h z
    have hr : (R.literalForestNodeEquiv (i.1,i.2)).val = k := by
      change (R.literalForestNodeEquiv i).val = k
      exact congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,h⟩)
    have hPrev : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (i.1,i.2)).val prev := hr.symm ▸ ih h.le p z.1
    have hh := R.originalCCZNodeRefinement_invariant leaf prev i.1 i.2 hPrev split tracks cap F
      a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 fallback hFallback next
    rw [hr] at hh
    simpa only [originalCCZForestHiddenClear,dif_pos h] using hh

/-- The strict original refinement determines the one private order
compatible with both its decoded use labels and the visible members. -/
def originalCCZForestHiddenOrder (H : Type) (k : ℕ) (hk : k < R.nodes) (p : cvqcPrivate1_Visible v P start k)
    (a : OriginalCCZVisibleCell v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) : cvqcPrivate1_Order :=
  let h := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
  (originalNodeSelectedOrderEquiv (originalCCZNodeRefinementLabels (bad := cvqcPrivate1_bad leaf k hk) h).1).symm a.2.1

/-- The raw-width guards retained by the exact selected Pauli read. -/
def originalCCZForestVisibleWidth {n : ℕ} (v : ℕ) (F : NativePacketPathFields n) (cap : ℕ) : Prop :=
  ((∀ i : Fin (14*10), nativeUseLayerGroupWidth v i ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw i)).take cap).length) ∧
    36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length) ∧
  (∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take cap).length)

/-- The final original Bell reply has positive width, so a complete
guarded node requires all its literal prover steps. -/
theorem originalCCZForestVisibleWidth_length (v : ℕ) (P : Prover) (send : Transcript → Str) (clock cap : ℕ)
    (reply : Path P clock cvqcPrivate1_Rounds) (prior : Transcript)
    (h : originalCCZForestVisibleWidth v (NativePacketPathFields.adaptive P send clock cvqcPrivate1_Rounds reply prior) cap) :
    clock+154 ≤ P.steps.length := by
  let F := NativePacketPathFields.adaptive P send clock cvqcPrivate1_Rounds reply prior
  let last : Fin 11 := ⟨10,by decide⟩
  have hLast := h.2 last
  have hWidth : 2*(3*7^v) ≤ (F.step 153).outW.length := by
    have hLen : ((List.ofFn (F.raw 153)).take cap).length ≤ (F.step 153).outW.length := by
      rw [List.length_take,List.length_ofFn]
      exact min_le_right _ _
    exact (show 2*(3*7^v) ≤ ((List.ofFn (F.raw 153)).take cap).length from hLast).trans hLen
  have hStep : 0 < (F.step 153).outW.length := (by positivity : 0 < 2*(3*7^v)).trans_le hWidth
  by_contra hn
  have hMissing : P.steps[clock+153]? = none := List.getElem?_eq_none (by omega)
  dsimp only [F] at hStep
  rw [NativePacketPathFields.adaptive_step P send clock cvqcPrivate1_Rounds reply prior 153 (by decide : 153 < cvqcPrivate1_Rounds),hMissing] at hStep
  exact Nat.lt_irrefl 0 hStep

/-- The strict clear weight uses the same normalized original parent
as its selected low readout. The public selector is kept in a separate
guard, so that it can be averaged against the original order tape. -/
def originalCCZForestHiddenLowWeight (H : Type) (base : H → cvqcPrivate1_Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (hk : k < R.nodes) (p : cvqcPrivate1_Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (z : OriginalCCZNodeRefinement split tracks R.π cap (cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk)
      (cvqcPrivate1_raw (v := v) cap (cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk)) (cvqcPrivate1_bad leaf k hk)) : ℝ :=
  let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk
  let i := cvqcPrivate1_address (R := R) k hk
  let clear := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p h
  let q := a.2.2.1
  let s := a.2.2.2.1
  let d := a.2.2.2.2.1
  if originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split q s d (cvqcPrivate1_bad leaf k hk) then
    originalCCZNodeRefinementWeight split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) q s d (fun r => clear i.1 (i.2.childSource r))
      (fun _ => True) z
  else 0

theorem originalCCZForestHiddenLowWeight_subprobability (H : Type) (base : H → cvqcPrivate1_Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (hk : k < R.nodes) (p : cvqcPrivate1_Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk
    let W (z : OriginalCCZNodeRefinement split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) (cvqcPrivate1_bad leaf k hk)) :=
      originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a h z
    (∀ z, 0 ≤ W z) ∧ (∑ z : OriginalCCZNodeRefinement split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) (cvqcPrivate1_bad leaf k hk), W z) ≤ 1 := by
  intro F W
  let i := cvqcPrivate1_address (R := R) k hk
  let clear := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p h
  have hr : (R.literalForestNodeEquiv (i.1,i.2)).val = k :=
    congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩)
  have inv : R.OriginalCCZForestClearInvariant leaf (R.literalForestNodeEquiv (i.1,i.2)).val clear := hr.symm ▸
    originalCCZForestHiddenClear_invariant split tracks start gates reports cap leaf initial H base hBase fallback hFallback k hk.le p h
  have hc (r : Fin 14) : nativePlainMass (clear i.1 (i.2.childSource r)) = 1 :=
    (R.originalCCZForestClearInvariant_child leaf clear i.1 i.2 inv r).1
  have hW := originalCCZNodeRefinementWeight_subprobability split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F)
    a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (fun r => clear i.1 (i.2.childSource r)) hc (fun _ => True) (cvqcPrivate1_bad leaf k hk)
  by_cases hs : originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (cvqcPrivate1_bad leaf k hk)
  · simpa only [W,originalCCZForestHiddenLowWeight,F,if_pos hs] using hW
  · simp only [W,originalCCZForestHiddenLowWeight,F,if_neg hs,Finset.sum_const_zero,le_refl,implies_true, true_and,zero_le_one]

/-- The visible prefix fixes the disclosed members in chronological
order. -/
def originalCCZForestDisclosedOrders : (k : ℕ) → cvqcPrivate1_Visible v P start k → Fin k → cvqcPrivate1_Order
  | 0, () => Fin.elim0
  | k+1, (p,a) => Fin.lastCases a.2.1 (originalCCZForestDisclosedOrders k p)

/-- The hidden prefix records the actual strict decoded use labels at
each original clock, preserving their dependence on the code. -/
def originalCCZForestHiddenLabels (H : Type) :
    (k : ℕ) → (p : cvqcPrivate1_Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p → Fin k → cvqcPrivate1_UseLabels
  | 0, (), _ => Fin.elim0
  | k+1, (p,a), z =>
    let old := originalCCZForestHiddenLabels H k p z.1
    if hk : k < R.nodes then
      let h := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
      Fin.lastCases (originalCCZNodeRefinementLabels (bad := cvqcPrivate1_bad leaf k hk) h).1 old
    else Fin.lastCases (fun _ => default) old

attribute [local irreducible] originalCCZForestHiddenLabels originalCCZForestDisclosedOrders

/-- Integrate the original private order tape after fixing a visible
and a strict clear prefix. The read may retain an arbitrary dependence
on the private tape. -/
theorem originalCCZForestHiddenOrder_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (H : Type) (k : ℕ) (p : cvqcPrivate1_Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (read : (Fin k → cvqcPrivate1_Order) → Y) :
    let label := originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z
    let member := originalCCZForestDisclosedOrders start k p
    let selected (i : Fin k) := (originalNodeSelectedOrderEquiv (label i)).symm (member i)
    (Fintype.card (Fin k → cvqcPrivate1_Order) : ℂ)⁻¹ • (∑ order : Fin k → cvqcPrivate1_Order,
      if ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (label i j).2.2) (order i j) then read order else 0) =
      ((Fintype.card cvqcPrivate1_Order : ℂ)⁻¹)^k • read selected := by
  intro label member selected
  have hMean := originalForestSelectedOrder_mean (K := Fin k) (Y := Y) label member read
  change ((Fintype.card cvqcPrivate1_Order : ℂ)⁻¹)^(Fintype.card (Fin k)) • read selected = _ at hMean
  rw [Fintype.card_fin] at hMean
  refine Eq.trans ?_ hMean.symm
  apply congrArg ((Fintype.card (Fin k → cvqcPrivate1_Order) : ℂ)⁻¹ • ·)
  refine Finset.sum_congr rfl fun order _ => ?_
  by_cases h : ∀ i j, member i j = orderedNativeUseMembers (useDecodedBit (label i j).2.2) (order i j)
  · simp only [if_pos h]
  · simp only [if_neg h]

/-- The clear weight of one complete original visible and hidden
prefix is the product of the normalized low weights on that actual
trajectory. Its independent private order guards are charged by the
chronological selector mean. -/
def originalCCZForestHiddenWeight (H : Type) (base : H → cvqcPrivate1_Clear R) (initialWeight : H → ℝ)
    (fallback : RegisterBasis v 3 → ℂ) :
    (k : ℕ) → (p : cvqcPrivate1_Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p → ℝ
  | 0, (), z => initialWeight z
  | k+1, (p,a), z =>
    if hk : k < R.nodes then
      originalCCZForestHiddenWeight H base initialWeight fallback k p z.1 *
        originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a z.1
          (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
    else 0

/-- The total original clear trajectory weight stays at most one at
each fixed visible prefix and private code. -/
theorem originalCCZForestHiddenWeight_subprobability (H : Type) [Fintype H] (base : H → cvqcPrivate1_Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (initialWeight : H → ℝ) (hInitial : (∀ h, 0 ≤ initialWeight h) ∧ ∑ h, initialWeight h ≤ 1)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (hk : k ≤ R.nodes) (p : cvqcPrivate1_Visible v P start k) :
    let weight := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p
    (∀ z, 0 ≤ weight z) ∧ ∑ z, weight z ≤ 1 := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact hInitial
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have hk' : k < R.nodes := hk
    let Hp := OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p
    let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk'
    let Z := OriginalCCZNodeRefinement split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) (cvqcPrivate1_bad leaf k hk')
    let instZ : Fintype Z := inferInstanceAs (Fintype (OriginalCCZNodeRefinement split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) (cvqcPrivate1_bad leaf k hk')))
    let I := if h : k < R.nodes then
      let F := cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a h
      OriginalCCZNodeRefinement split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) (cvqcPrivate1_bad leaf k h)
      else Unit
    letI : Fintype I := by
      unfold I
      split <;> infer_instance
    let W (h : Hp) := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p h
    let Wlocal (h : Hp) (z : Z) := originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback
      k hk' p a h z
    let e : I ≃ Z := Equiv.cast (dif_pos hk')
    let Hn := OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)
    let eProd : Hn ≃ Hp × I := Equiv.refl (Hp × I)
    let weight (z : Hn) := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback (k+1) (p,a) z
    obtain ⟨hW,hWsum⟩ := ih hk'.le p
    have hLocal (h : Hp) := originalCCZForestHiddenLowWeight_subprobability split tracks start gates reports cap leaf initial
      H base hBase fallback hFallback k hk' p a h
    change (∀ z : Hn, 0 ≤ weight z) ∧ _
    have hProduct (z : Hp × I) :
        originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback (k+1) (p,a) z =
          W z.1 * Wlocal z.1 (e.toFun z.2) := by
      simp only [originalCCZForestHiddenWeight,dif_pos hk',W,Wlocal,e,originalCCZForestChosenRefinement]
      rfl
    refine ⟨?_,?_⟩
    · intro z
      rw [show weight z = _ from hProduct (eProd.toFun z)]
      exact mul_nonneg (hW (eProd.toFun z).1) ((hLocal (eProd.toFun z).1).1 (e.toFun (eProd.toFun z).2))
    let weightProd (z : Hp × I) := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback (k+1) (p,a) z
    have hSum : (∑ z : Hn, weight z) = ∑ z : Hp × I, weightProd z := Fintype.sum_equiv eProd _ _ fun _ => rfl
    change (∑ z : Hn, weight z) ≤ 1
    rw [hSum,Fintype.sum_prod_type]
    have hReindex (h : Hp) := @Fintype.sum_equiv I Z ℝ inferInstance instZ inferInstance e
      (fun z : I => Wlocal h (e.toFun z)) (fun z : Z => Wlocal h z) (fun _ => rfl)
    refine (Finset.sum_le_sum fun h _ => ?_).trans hWsum
    simp only [weightProd,hProduct,← Finset.mul_sum]
    rw [hReindex h]
    exact (mul_le_mul_of_nonneg_left (hLocal h).2 (hW h)).trans_eq (mul_one _)

/-- The original hidden refinement kernel joins a successor to its
actual predecessor, preserving all earlier strict decoded choices. -/
def originalCCZForestHiddenKernel (H : Type) (base : H → cvqcPrivate1_Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (p : cvqcPrivate1_Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (old : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) : ℝ :=
  if hk : k < R.nodes then
    if z.1 = old then
      originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a z.1
        (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
    else 0
  else 0

/-- At an original visible prefix the exact conditional clear product
is the weight of its finite dependent chronological fold. -/
theorem originalCCZForestHiddenWeight_eq_dependentWeight (H : Type) [Fintype H]
    (base : H → cvqcPrivate1_Clear R) (initialWeight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (p : cvqcPrivate1_Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    originalCCZDependentWeight (fun _ : Unit => initialWeight)
      (fun k p a _ => originalCCZForestHiddenKernel split tracks start gates reports cap leaf initial H base fallback k p a) k p () z =
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p z := by
  induction k with
  | zero => rcases p with ⟨⟩; rfl
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    simp only [originalCCZDependentWeight,originalCCZForestHiddenKernel,originalCCZForestHiddenWeight]
    by_cases hk : k < R.nodes
    · simp only [dif_pos hk,ih]
      rw [Finset.sum_eq_single_of_mem z.1 (Finset.mem_univ _) (fun u _ hu => by rw [if_neg (Ne.symm hu),mul_zero]),if_pos rfl]
    · simp only [dif_neg hk,mul_zero,Finset.sum_const_zero]

/-- The original private order guard on an actual strict successor is
the equality with its uniquely recovered current order. -/
def originalCCZForestHiddenGuardedKernel (H : Type) (base : H → cvqcPrivate1_Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (orders : ℕ → cvqcPrivate1_Order) (k : ℕ) (p : cvqcPrivate1_Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (old : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) : ℝ :=
  if hk : k < R.nodes then
    if orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z then
      originalCCZForestHiddenKernel split tracks start gates reports cap leaf initial H base fallback k p a old z
    else 0
  else 0

/-- The guarded fold uses the same clear trajectory product with the
strict compatible original order coordinates. -/
def originalCCZForestHiddenCompatible (H : Type) (orders : ℕ → cvqcPrivate1_Order)
    (k : ℕ) (p : cvqcPrivate1_Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) : Prop :=
  ∀ i : Fin k, orders i = (originalNodeSelectedOrderEquiv
    (originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z i)).symm
      (originalCCZForestDisclosedOrders start k p i)

theorem originalCCZForestHiddenCompatible_succ (H : Type) (orders : ℕ → cvqcPrivate1_Order)
    (k : ℕ) (hk : k < R.nodes) (p : cvqcPrivate1_Visible v P start k) (a : OriginalCCZVisibleCell v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) (p,a)) :
    originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders (k+1) (p,a) z ↔
      orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z ∧
      originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders k p z.1 := by
  unfold originalCCZForestHiddenCompatible
  have hLast : originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H (k+1) (p,a) z (Fin.last k) =
      (originalCCZNodeRefinementLabels (bad := cvqcPrivate1_bad leaf k hk)
        (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)).1 := by
    simp only [originalCCZForestHiddenLabels,dif_pos hk,Fin.lastCases_last]
  have hOld (i : Fin k) :
      originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H (k+1) (p,a) z i.castSucc =
      originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z.1 i := by
    simp only [originalCCZForestHiddenLabels,dif_pos hk,Fin.lastCases_castSucc]
  constructor
  · intro h
    have ht := h (Fin.last k)
    simp only [hLast,originalCCZForestDisclosedOrders,Fin.lastCases_last,Fin.val_last] at ht
    refine ⟨ht,fun i => ?_⟩
    have hi := h i.castSucc
    simpa only [hOld,originalCCZForestDisclosedOrders,Fin.lastCases_castSucc,Fin.val_castSucc] using hi
  · intro ⟨h,ho⟩ i
    revert i
    apply Fin.lastCases
    · simpa only [hLast,originalCCZForestDisclosedOrders,Fin.lastCases_last,Fin.val_last,originalCCZForestHiddenOrder] using h
    · intro i
      simpa only [hOld,originalCCZForestDisclosedOrders,Fin.lastCases_castSucc,Fin.val_castSucc] using ho i

theorem originalCCZForestHiddenGuardedWeight_eq (H : Type) [Fintype H] (base : H → cvqcPrivate1_Clear R)
    (initialWeight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ) (orders : ℕ → cvqcPrivate1_Order)
    (k : ℕ) (p : cvqcPrivate1_Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    originalCCZDependentWeight (fun _ : Unit => initialWeight)
      (fun k p a _ => originalCCZForestHiddenGuardedKernel split tracks start gates reports cap leaf initial H base fallback orders k p a)
      k p () z =
      if originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders k p z then
        originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base initialWeight fallback k p z else 0 := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    simp only [originalCCZDependentWeight,originalCCZForestHiddenCompatible,originalCCZForestHiddenWeight,Fin.forall_fin_zero,if_true]
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · simp only [originalCCZDependentWeight,originalCCZForestHiddenGuardedKernel,originalCCZForestHiddenKernel,
        originalCCZForestHiddenWeight,dif_pos hk,
        originalCCZForestHiddenCompatible_succ split tracks start gates reports cap leaf initial H orders k hk p a z]
      by_cases hc : orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z
      · simp only [hc,if_true,true_and]
        rw [Finset.sum_eq_single_of_mem z.1 (Finset.mem_univ _) (fun u _ hu => by rw [if_neg (Ne.symm hu),mul_zero]),if_pos rfl,ih]
        split <;> simp only [zero_mul]
      · simp only [hc,if_false,false_and,mul_zero,Finset.sum_const_zero]
    · simp only [originalCCZDependentWeight,originalCCZForestHiddenGuardedKernel,originalCCZForestHiddenWeight,
        dif_neg hk,mul_zero,Finset.sum_const_zero,ite_self]

/-- The named-node hidden reindexing preserves the physical selector,
the normalized next plaintext, and the exact low weight. -/
theorem originalCCZForestHiddenSnocAt_data (H : Type) (base : H → cvqcPrivate1_Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (p : cvqcPrivate1_Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H
      ((R.literalForestNodeEquiv (j,node)).val+1) (p,a))
    (keep : (cvqcPrivate1_UseLabels × (Fin 11 → BellLabel)) → Prop) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let hk := (R.literalForestNodeEquiv (j,node)).isLt
    let F := cvqcPrivate1_fieldsAt split tracks start gates reports cap leaf initial j node p a
    let e := originalCCZForestHiddenSnocAt split tracks start gates reports cap leaf initial R.π H j node p a
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p (e z).1
    let child (i : Fin 14) := prev j (node.childSource i)
    let bad := R.originalCCZNodeBadIndex leaf j node
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
      child fallback (e z).2
    (e z).1 = z.1 ∧
    originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z =
      (originalNodeSelectedOrderEquiv (originalCCZNodeRefinementLabels (bad := bad) (e z).2).1).symm a.2.1 ∧
    originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback (k+1) (p,a) z =
      Function.update prev j (Function.update (prev j) (.inr node) parent) ∧
    ((originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 bad) →
      (if keep (originalCCZNodeRefinementLabels (bad := bad) (e z).2) then
        originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a
          (e z).1 (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
        else 0) =
      originalCCZNodeRefinementWeight split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 child keep (e z).2) := by
  intro k hk F e prev child badAt parent
  let refinement := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z
  have hF := cvqcPrivate1_hFieldAddress split tracks start gates reports cap leaf initial j node p a
  have hBad := cvqcPrivate1_hBadAddress leaf j node
  have hIndex : cvqcPrivate1_address (R := R) k hk = (j,node) := R.literalForestNodeEquiv.symm_apply_apply (j,node)
  have hj : (cvqcPrivate1_address (R := R) k hk).1 = j := congrArg Prod.fst hIndex
  have hn : (cvqcPrivate1_address (R := R) k hk).2 = node := congrArg Prod.snd hIndex
  have hRaw := originalCCZNodeRefinement_cast split tracks R.π cap hF hBad a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 child fallback
    (fun _ => True) refinement
  change originalCCZNodeRefinementLabels (bad := cvqcPrivate1_bad leaf k hk) refinement = originalCCZNodeRefinementLabels (bad := badAt) (e z).2 ∧
    _ = parent ∧ _ = _ at hRaw
  refine ⟨rfl,?_,?_,?_⟩
  · unfold originalCCZForestHiddenOrder
    exact congrArg (fun b => (originalNodeSelectedOrderEquiv b.1).symm a.2.1) hRaw.1
  · rw [originalCCZForestHiddenClear_succ split tracks start gates reports cap leaf initial R.π H base fallback k hk p a z]
    simp only [hj,hn]
    exact congrArg (fun v => Function.update prev j (Function.update (prev j) (.inr node) v)) hRaw.2.1
  · intro hw
    have hw' : originalCCZForestVisibleWidth v (cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk) cap ∧
        originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (cvqcPrivate1_bad leaf k hk) := by
      rw [hF,hBad]
      exact hw
    unfold originalCCZForestHiddenLowWeight
    dsimp only
    rw [if_pos hw']
    simp only [hj,hn]
    rw [originalCCZNodeRefinementWeight_keep split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 child keep]
    exact if_congr Iff.rfl hRaw.2.2 rfl

theorem originalCCZForestHiddenGuardedKernel_at (H : Type) (base : H → cvqcPrivate1_Clear R) (fallback : RegisterBasis v 3 → ℂ)
    (orders : ℕ → cvqcPrivate1_Order) (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (p : cvqcPrivate1_Visible v P start (R.literalForestNodeEquiv (j,node)).val)
    (a : OriginalCCZVisibleCell v P start (R.literalForestNodeEquiv (j,node)).val)
    (old : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H
      (R.literalForestNodeEquiv (j,node)).val p)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H
      ((R.literalForestNodeEquiv (j,node)).val+1) (p,a))
    (keep : (cvqcPrivate1_UseLabels × (Fin 11 → BellLabel)) → Prop)
    (hKeep : ∀ b, keep b ↔ ∀ i, a.2.1 i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2)
      (orders (R.literalForestNodeEquiv (j,node)).val i)) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let F := cvqcPrivate1_fieldsAt split tracks start gates reports cap leaf initial j node p a
    let badAt := R.originalCCZNodeBadIndex leaf j node
    let e := originalCCZForestHiddenSnocAt split tracks start gates reports cap leaf initial R.π H j node p a
    let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p old
    originalCCZForestHiddenGuardedKernel split tracks start gates reports cap leaf initial H base fallback orders k p a old z =
      if (e z).1 = old ∧ originalCCZForestVisibleWidth v F cap ∧
          originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt then
        originalCCZNodeRefinementWeight split tracks R.π cap F (cvqcPrivate1_raw (v := v) cap F) a.2.2.1 a.2.2.2.1 a.2.2.2.2.1
          (fun i => prev j (node.childSource i)) keep (e z).2
      else 0 := by
  intro k F badAt e prev
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  obtain ⟨hPrev,hOrder,_,hW⟩ := originalCCZForestHiddenSnocAt_data split tracks start gates reports cap leaf initial H base
    fallback j node p a z keep
  have hSel : orders k = originalCCZForestHiddenOrder split tracks start gates reports cap leaf initial H k hk p a z ↔
      keep (originalCCZNodeRefinementLabels (bad := badAt) (e z).2) := by
    rw [hOrder,hKeep]
    exact (originalNodeSelectedOrderEquiv_iff _ _ _).symm
  simp only [originalCCZForestHiddenGuardedKernel,originalCCZForestHiddenKernel,dif_pos hk]
  by_cases hp : (e z).1 = old
  · subst old
    rw [if_pos hPrev.symm]
    by_cases hl : originalCCZForestVisibleWidth v F cap ∧ originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt
    · rw [if_pos (And.intro rfl hl)]
      have hEq := hW hl
      change (if keep (originalCCZNodeRefinementLabels (bad := badAt) (e z).2) then
        originalCCZForestHiddenLowWeight split tracks start gates reports cap leaf initial H base fallback k hk p a
          (e z).1 (originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a hk z)
        else 0) = _ at hEq
      by_cases h : keep (originalCCZNodeRefinementLabels (bad := badAt) (e z).2)
      · rw [if_pos (hSel.mpr h)]
        rw [if_pos h,hPrev] at hEq
        exact hEq
      · rw [if_neg (h ∘ hSel.mp)]
        rw [if_neg h] at hEq
        exact hEq
    · have hl' : ¬(originalCCZForestVisibleWidth v (cvqcPrivate1_fields split tracks start gates reports cap leaf initial k p a hk) cap ∧
          originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 (cvqcPrivate1_bad leaf k hk)) := by
        rw [cvqcPrivate1_hFieldAddress split tracks start gates reports cap leaf initial j node p a,cvqcPrivate1_hBadAddress leaf j node]
        exact hl
      have hBoth : ¬ ((e z).1 = (e z).1 ∧ originalCCZForestVisibleWidth v F cap ∧
        originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt) := fun h => hl h.2
      rw [if_neg hBoth]
      simp only [originalCCZForestHiddenLowWeight,if_neg hl',ite_self]
  · have hp' : z.1 ≠ old := hPrev ▸ hp
    have hBoth : ¬ ((e z).1 = old ∧ originalCCZForestVisibleWidth v F cap ∧
        originalCCZNodeLow v split a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 badAt) := fun h => hp h.1
    rw [if_neg hp',if_neg hBoth]
    simp only [ite_self]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestTargetPads


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate2_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate2_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate2_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate2_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate2_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- The uniform terminal occupied pad table agrees with every actual
initialized, fresh, and retained CCZ pad read by the original target
on its completed boundary witness. -/
theorem selectedPadInput_eq_of_terminal
    {ambient lam start gates reports : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (R : NativeCCZRun (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient) (member : cvqcPrivate2_Roots R → CCZPublicMembers (cvqcPrivate2_D lam C))
    (L : OriginalCCZPhysicalBoundaryFamily R member R.nodes Vfy x start gates reports split tracks lam C)
    (hDepth : 0 < cvqcPrivate2_D lam C) (hSlots : ∀ k : PreparationTreeKind,
      6*k.resourceRows (cvqcPrivate2_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ reports)
    (p : R.originalCCZForestSlots lam C R.nodes member → Pad (Positions (cvqcPrivate2_V lam C)))
    (initial : RegisterKeys (cvqcPrivate2_V lam C) (cvqcPrivate2_Width lam C)) :
    let W := L.witness p
    let B := W.layout
    let plans := preparationRosterPlans (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) B.bits B.perm (cvqcPrivate2_Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) lam C
      (B.fourReplay gates reports hSlots).originalRosterKeyTape.1).1
    L.fresh p = targetOriginalFreshPacketPadEquiv (cvqcPrivate2_V lam C) lam C bank →
    (∀ q : Fin (cvqcPrivate2_Width lam C), ∃ K : PreparationLeafPlacement .zero (cvqcPrivate2_V lam C) B.base ambient B.sourceRounds plans,
      B.roster[q.val]? = some (distillationKeyRecords (K.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate2_V lam C))
        (K.distillationBank B.keys) 0 (cvqcPrivate2_D lam C) ⟨0,by decide⟩) →
    B.selectedPadInput W.run W.jobs hDepth W.seed initial =
      R.targetOriginalCCZForestTerminalPadEquiv L.originalJobs hDepth member p := by
  intro W B plans bank hFresh hKeys
  let key := B.selectedPadInput W.run W.jobs hDepth W.seed initial
  let canonical := R.targetOriginalCCZForestTerminalPadEquiv L.originalJobs hDepth member p
  let slots := R.targetOriginalCCZForestTerminalSlotsEquiv L.originalJobs hDepth member
  let E := targetOriginalFreshPacketPadEquiv (cvqcPrivate2_V lam C) lam C
  let J := targetOriginalRetainedPadInputEquiv (cvqcPrivate2_V lam C) lam C
  have hBanks : canonical.originalFreshBanks = bank := by
    apply E.injective
    funext a
    let here : R.originalCCZForestSlots lam C R.nodes member := ⟨.inr a,trivial⟩
    have hHere : slots (.inl a) = here := Subtype.ext rfl
    have hRead : E canonical.originalFreshBanks a = p (slots (.inl a)) :=
      R.targetOriginalCCZForestTerminalPadEquiv_fresh L.originalJobs hDepth member p a
    exact hRead.trans ((congrArg p hHere).trans
      ((L.freshKey_of_pad R member p a).symm.trans (congrFun hFresh a)))
  have hRoot (i : TargetCCZIndex lam C) : (canonical.ccz i).1 = (key.ccz i).1 := by
    let j := targetOriginalCCZRootEquiv R L.originalJobs i
    let k := targetOriginalCCZRootEquiv W.run W.jobs i
    let hJobs := L.originalJobs.trans W.jobs.symm
    let root := cczTreeRoot hDepth
    let first := k.val*cczDistillationNodes (cvqcPrivate2_D lam C)
    let actual := cczStateMembers (depth := cvqcPrivate2_D lam C) first W.seed.verifierState
    let block := W.run.originalCCZReplayBlock B W.jobs k
    let live (r : Fin 3) := block.liveTreePad B.keyDigits W.seed (root.retainedPacket actual r)
    have hIndex : R.originalCCZRootIndexEquiv W.run hJobs j = k := Fin.ext rfl
    have hN := R.literalForestNodeEquiv_of_jobs W.run hJobs j root
    have hDone := (R.literalForestNodeEquiv (j,root)).isLt
    have hSelected : W.member k root = member j root := by
      have h := L.selected p j root hDone
      rwa [hIndex] at h
    have hUsed : (W.run.literalForestNodeEquiv (k,root)).val < R.nodes := by
      rw [← hIndex,hN]
      exact hDone
    have hActual : actual root = member j root := (W.frontier.usedMembers k root hUsed).trans hSelected
    have hRaw (r : Fin 3) : W.seed.live (targetCCZRootPlacement block hDepth first W.seed)
        (targetCCZRootOrigin block hDepth first W.seed B.keyDigits) r = live r :=
      block.targetCCZRootPad_eq_liveTreePad hDepth first W.seed B.keyDigits r
    have hChart := B.selectedDecoderRoot_fromLedger W.run W.jobs W.roster hDepth W.seed initial i live (funext hRaw)
    have hKey : padComponents (Positions (cvqcPrivate2_V lam C)) ∘ (key.ccz i).1 = live := hChart.2.2
    funext r
    apply (padComponents (Positions (cvqcPrivate2_V lam C))).injective
    let here := slots (.inr (i,r))
    have hRead : padComponents (Positions (cvqcPrivate2_V lam C)) ((canonical.ccz i).1 r) = p here :=
      R.targetOriginalCCZForestTerminalPadEquiv_magic L.originalJobs hDepth member p i r
    have hPad : W.physicalPad (L.fresh p) (.inl (k,root.retainedPacket (member j) r)) = p here := by
      have h := L.pad p here
      change W.physicalPad (L.fresh p) (.inl (R.originalCCZRootIndexEquiv W.run hJobs j,root.retainedPacket (member j) r)) = p here at h
      rwa [hIndex] at h
    have hPacket : root.retainedPacket (member j) r = root.retainedPacket actual r := by
      unfold CCZTreeNode.retainedPacket
      rw [hActual]
    have hLive : W.physicalPad (L.fresh p) (.inl (k,root.retainedPacket (member j) r)) = live r :=
      congrArg (block.liveTreePad B.keyDigits W.seed) hPacket
    exact hRead.trans (hPad.symm.trans (hLive.trans (congrFun hKey r).symm))
  have hInput : bank.targetInput (fun i => (key.ccz i).1) = key :=
    B.actualFourPadBanks_targetInput hSlots W.run W.jobs W.roster.symm hDepth W.seed initial hKeys
  have hRoots : (fun i : TargetCCZIndex lam C => (canonical.ccz i).1) = fun i => (key.ccz i).1 :=
    funext hRoot
  have hBoth := congrArg₂ (fun f k => f.targetInput k) hBanks hRoots
  exact hInput.symm.trans (hBoth.symm.trans (J.apply_symm_apply canonical))

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighOrder


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate3_Order := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate3_UseLabels := Fin 14 → UseDecodedRecord
private abbrev cvqcPrivate3_BellLabels := Fin 11 → BellLabel
private abbrev cvqcPrivate3_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate3_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate3_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : cvqcPrivate3_UseLabels) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

private theorem cvqcPrivate3_currentOrder_output_bound {W O B D U : Type*}
    [Fintype O] [Fintype B] [Fintype D] [Fintype U] {A : B → Type*} [∀ b, Fintype (A b)]
    (accept : Finset W) (keep : B → U → Prop) (selected : B → U)
    (hKeep : ∀ b o, keep b o ↔ o = selected b)
    (f : (b : B) → A b → D → W → U → O → ℂ)
    (charge : (b : B) → A b → D → W → ℝ)
    (h : ∀ b a d w o, (∑ u, (f b a d w o u).re) ≤ charge b a d w) :
    (∑ o : U, ∑ u, ((∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D,
      if keep b o then f b a d w o else 0) u).re) ≤
      ∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D, charge b a d w := by
  let value (o : U) (w : W) (b : B) (a : A b) (d : D) :=
    if keep b o then ∑ u, (f b a d w o u).re else 0
  have hRe :
      (∑ o : U, ∑ u, ((∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D,
        if keep b o then f b a d w o else 0) u).re) =
      ∑ o : U, ∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D, value o w b a d := by
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [Finset.sum_apply,Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun decoded _ => ?_
    by_cases h : keep b o
    · simp only [value,if_pos h]
    · simp only [value,if_neg h,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero]
  rw [hRe,Finset.sum_comm]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d _ => ?_
  simp only [value,hKeep]
  let o := selected b
  rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _) (fun t _ ht => if_neg ht),if_pos rfl]
  exact h b a d w o

private theorem cvqcPrivate3_selectedOutput_nonneg {W O B D : Type*} [Fintype B] [Fintype D] {A : B → Type*} [∀ b, Fintype (A b)]
    (accept : Finset W) (keep : B → D → Prop) (f : (b : B) → A b → D → W → O → ℂ)
    (h : ∀ b a d w o, 0 ≤ (f b a d w o).re) (o : O) :
    0 ≤ ((∑ w ∈ accept, ∑ b : B, ∑ a : A b, ∑ d : D, if keep b d then f b a d w else 0) o).re := by
  simp only [Finset.sum_apply,Complex.re_sum]
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun d _ => ?_
  by_cases hk : keep b d
  · rw [if_pos hk]
    exact h b a d w o
  · simp only [if_neg hk,Pi.zero_apply,Complex.zero_re,le_refl]

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)

/-- The sum over current original order bits of positive selected
readers of one fixed ciphertext cell is bounded by its unselected
trace read. The outside and clear columns are held fixed. -/
theorem originalNodePauliReadout_orderTrace_le {n : ℕ} {O : Type*} [Fintype O]
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : cvqcPrivate3_Mask v) (s : cvqcPrivate3_Syn v × cvqcPrivate3_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : cvqcPrivate3_Order → Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ o (A : Matrix (Qubits n) (Qubits n) ℂ), A.PosSemidef →
      (∑ u, (read o A u).re) ≤ A.trace.re) :
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let N := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
      (P.originalNodeEncoderOuter node member split tr F G)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let sample (b : cvqcPrivate3_UseLabels) (y : cvqcPrivate3_Outcomes v split tr π raw b) (decoded : cvqcPrivate3_BellLabels) (w : cvqcPrivate3_Syn v) :=
      P.originalNodeOutsideBellSlice node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y (w+s.1)
        decoded d records (originalPlacedTailReports v cap F) N live ψ out
    let keep (o : cvqcPrivate3_Order) (b : cvqcPrivate3_UseLabels × cvqcPrivate3_BellLabels) :=
      ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)
    (∑ o : cvqcPrivate3_Order, ∑ u, (P.originalNodePauliReadout node member split tr π cap F q s d G live ψ out (read o) (keep o) u).re) ≤
      ∑ w ∈ nativeOriginalSyndromeAccept v π, ∑ b : cvqcPrivate3_UseLabels, ∑ y : cvqcPrivate3_Outcomes v split tr π raw b,
        ∑ decoded : cvqcPrivate3_BellLabels, (sample b y decoded w).trace.re := by
  intro raw N records sample keep
  have hPSD (b : cvqcPrivate3_UseLabels) (y : cvqcPrivate3_Outcomes v split tr π raw b) (decoded : cvqcPrivate3_BellLabels) (w : cvqcPrivate3_Syn v) :
      (sample b y decoded w).PosSemidef :=
    P.originalNodeOutsideBellSlice_posSemidef node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y
      (w+s.1) decoded d records (originalPlacedTailReports v cap F) N live ψ out
  unfold originalNodePauliReadout
  apply cvqcPrivate3_currentOrder_output_bound (nativeOriginalSyndromeAccept v π)
    (fun b o => ∀ i, member node i = orderedNativeUseMembers (useDecodedBit (b i).2.2) (o i))
    (fun b => (NativeCCZRun.originalNodeSelectedOrderEquiv b).symm (member node))
    (fun b o => NativeCCZRun.originalNodeSelectedOrderEquiv_iff b (member node) o)
    (fun b y decoded w o => read o (sample b y decoded w)) (fun b y decoded w => (sample b y decoded w).trace.re)
    (fun b y decoded w o => hRead o _ (hPSD b y decoded w))

/-- Every actual selected Pauli contribution has nonnegative real
mass under its positive accepted suffix. -/
theorem originalNodePauliReadout_re_nonneg {n : ℕ} {O : Type*}
    [Fintype (P.OriginalNodeLoadedReference node member)] [DecidableEq (P.OriginalNodeLoadedReference node member)]
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields n)
    (q : cvqcPrivate3_Mask v) (s : cvqcPrivate3_Syn v × cvqcPrivate3_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits n) (Qubits ambient) ℂ) (live : RegisterKeys v 3)
    (ψ : (Fin 14 → RegisterBasis v 3) → ℂ) (out : QState ambient)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ)) (keep : cvqcPrivate3_UseLabels × cvqcPrivate3_BellLabels → Prop)
    (hRead : ∀ A : Matrix (Qubits n) (Qubits n) ℂ, A.PosSemidef → ∀ o, 0 ≤ (read A o).re)
    (o : O) :
    0 ≤ (P.originalNodePauliReadout node member split tr π cap F q s d G live ψ out read keep o).re := by
  let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
  let N := P.originalNodeCompressedCiphertextOperator node member split tr cap F q s d
    (P.originalNodeEncoderOuter node member split tr F G)
  let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
  let sample (b : cvqcPrivate3_UseLabels) (y : cvqcPrivate3_Outcomes v split tr π raw b) (decoded : cvqcPrivate3_BellLabels) (w : cvqcPrivate3_Syn v) :=
    P.originalNodeOutsideBellSlice node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y (w+s.1)
      decoded d records (originalPlacedTailReports v cap F) N live ψ out
  have hPSD (b : cvqcPrivate3_UseLabels) (y : cvqcPrivate3_Outcomes v split tr π raw b) (decoded : cvqcPrivate3_BellLabels) (w : cvqcPrivate3_Syn v) :
      (sample b y decoded w).PosSemidef :=
    P.originalNodeOutsideBellSlice_posSemidef node member split tr π cap (originalNodeFieldSuffix F 143) raw b q y
      (w+s.1) decoded d records (originalPlacedTailReports v cap F) N live ψ out
  unfold originalNodePauliReadout
  exact cvqcPrivate3_selectedOutput_nonneg (nativeOriginalSyndromeAccept v π) (fun b d => keep (b,d))
    (fun b y decoded w => read (sample b y decoded w)) (fun b y decoded w => hRead _ (hPSD b y decoded w)) o

end

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighReadout


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate4_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate4_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate4_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate4_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate4_Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate4_Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev cvqcPrivate4_Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)
private abbrev cvqcPrivate4_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate4_Root R → CCZPublicMembers depth)
variable (j : cvqcPrivate4_Root R) (node : CCZTreeNode depth)

private abbrev cvqcPrivate4_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate4_Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

attribute [local irreducible] packetBankPadMatrix NativeCCZRun.originalCCZForestOutsideClearProduct
  NativeCCZRun.originalCCZForestExterior NativeCCZRun.originalCCZForestPlaceOn pureNodeOutside

/-- The first-high contribution of a fixed original raw and Pauli cell,
summed over its authentic next pads, is bounded by the same literal
placed charge as the retained low cells. -/
theorem originalSelectedHighCell_read_le {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate4_rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry) (seed : cvqcPrivate4_Pads R member lam C (cvqcPrivate4_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate4_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate4_Fresh v lam ambient C)
    (retired : cvqcPrivate4_Root R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate4_Root R → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (cvqcPrivate4_rank R j node) clear)
    (code : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (hPlace : ∀ (i : cvqcPrivate4_Root R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u))
    (hFresh : ∀ a u, place (.inr a,u) = fresh (a,u))
    (F : NativePacketPathFields P.n) (q : cvqcPrivate4_Mask v) (s : cvqcPrivate4_Syn v × cvqcPrivate4_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Fin 14)
    (hBad : R.originalCCZNodeBadIndex leaf j node = some bad)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (opened : OriginalNodeOpenedKeys v)
    (nodeOrder : Fin 14 → Fin 3 → Bool) (high : cvqcPrivate4_Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some high)
    (hWidth : ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take (V.msgBound x)).length)
    (keep : cvqcPrivate4_Labels → Prop)
    (read : cvqcPrivate4_Pads R member lam C (cvqcPrivate4_rank R j node+1) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ p (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ), ρ.PosSemidef → (∑ o, (read p ρ o).re) ≤ ρ.trace.re) :
    let k := cvqcPrivate4_rank R j node
    let cap := V.msgBound x
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
    let outside := R.originalCCZForestPlaceOn place J
    let advance := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C (k+1) member)
    let ξ := R.originalCCZForestExterior all retired blank
    let p := Q.fullBankPlace node (member j)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let out := pureNodeOutside R member j node L seed hSlots clear order fresh retired blank
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let BF := originalNodeFieldSuffix F 143
    let cc (a : Fin 14) := clear j (node.childSource a)
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, cc i (a i)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let N := Q.originalNodeCompressedCiphertextOperator node (member j) split tracks cap F q s d
      (Q.originalNodeEncoderOuter node (member j) split tracks F G)
    let support := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) high
    letI : Fintype (cvqcPrivate4_Pads R member lam C (k+1)) := Fintype.ofFinite _
    (∀ z : Qubits ambient, ξ (ambientPacketBasis all z).2 = (∏ i : cvqcPrivate4_Root R, retired i z) * blank z) →
    (∀ a, SupportedAwayFrom (Set.range p) (out a)) →
    Disjoint (Set.range p) (Set.range outside) →
    Set.range all = Set.range p ∪ Set.range outside →
    Set.range advance = Set.range (Q.originalNodeDecoderActivePlace node (member j)) ∪ Set.range outside →
    (∀ z ∈ node.retiredNodePackets (member j), ∀ u, Q.place (z,u) ∉ Set.range advance) →
    (Fintype.card (cvqcPrivate4_Pads R member lam C (k+1)) : ℝ)⁻¹ * (∑ t : cvqcPrivate4_Pads R member lam C (k+1),
       ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b : Fin 14 → UseDecodedRecord, ∑ y : cvqcPrivate4_Outcomes v split tracks R.π raw b,
        ∑ decoded : Fin 11 → BellLabel, if keep (b,decoded) then
          ∑ o, (read t (Q.originalNodeOutsideBellSlice node (member j) split tracks R.π cap BF raw b q y (w+s.1)
            decoded d records (originalPlacedTailReports v cap F) N (D t).1 ψ (out (D t).2)) o).re else 0) ≤
      if support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) high).unchecked then
        ∑ i : cvqcPrivate4_Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (member j) split tracks cap F q s d all advance ξ G i l
      else 0 := by
  intro k cap J all outside advance ξ p D out raw BF cc ψ records N support
  letI : Fintype (cvqcPrivate4_Pads R member lam C (k+1)) := Fintype.ofFinite _
  intro hξ hOut hApart hAll hNext hRetired
  let φ := R.originalCCZForestOutsideClearProduct member j node
    (R.originalCCZForestPreparedOutsideGroup (L.witness seed).layout L.originalJobs member j node gates reports hSlots clear order)
  let key : (J → Pad (Positions v)) ≃ RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node) :=
    Equiv.arrowCongr (R.originalCCZForestSlotsIndex J) (Equiv.refl _)
  have ⟨hNorm,hOutside⟩ := pureNodeOutside_uniform R member j node L geometry seed hSlots clear order fresh retired blank
    leaf hClear code hOrder place hPlace hFresh hξ
  let E := originalCCZOutsideReferenceEquiv p outside all hApart hAll
  let word (l : RegisterKeys v _) := out (key.symm l)
  have hWord (l : RegisterKeys v _) (r : AmbientPacketReference p) :
      word l ((Q.fullNodeBankBasis node (member j)).symm (0,r)) =
        (packetBankPadMatrix R.π l *ᵥ φ) (E r).1 * ξ (E r).2 := by
    let z := (Q.fullNodeBankBasis node (member j)).symm (0,r)
    have hz : (ambientPacketBasis p z).2 = r :=
      congrArg Prod.snd ((Q.fullNodeBankBasis node (member j)).apply_symm_apply (0,r))
    have hChart := originalCCZOutsideReferenceChart_at p outside all hApart hAll z
    change E (ambientPacketBasis p z).2 = _ at hChart
    rw [hz] at hChart
    have h := hOutside (key.symm l) z
    change word l z = (packetBankPadMatrix R.π (key (key.symm l)) *ᵥ φ) (ambientPacketBasis outside z).1 *
      ξ (ambientPacketBasis all z).2 at h
    rw [key.apply_symm_apply] at h
    change word l z = (packetBankPadMatrix R.π l *ᵥ φ) (E r).1 * ξ (E r).2
    rw [congrArg Prod.fst hChart,congrArg Prod.snd hChart]
    exact h
  have hMagic := (R.originalCCZForestClearInvariant_child leaf clear j node hClear bad).1
  have hChild : ψ = fun a => originalNodeOneBadChildColumn v bad (cc bad) (fun _ : Unit => 1) a () := by
    funext a
    let f (i : Fin 14) := cc i (a i)
    change (∏ i, f i) = _
    rw [Fintype.prod_eq_mul_prod_compl bad]
    unfold originalNodeOneBadChildColumn
    rw [mul_one,Finset.prod_subtype ({bad}ᶜ) (fun i => by simp : ∀ i, i ∈ ({bad}ᶜ : Finset (Fin 14)) ↔ i ≠ bad) f]
    apply congrArg (cc bad (a bad) * ·)
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrFun (R.originalCCZNodeBadIndex_other leaf clear j node hClear bad hBad i.val i.prop) (a i)
  let T := cvqcPrivate4_Pads R member lam C (k+1)
  let LKey := RegisterKeys v 3
  let OKey := RegisterKeys v (R.originalCCZForestOutsideCount (lam := lam) (C := C) member j node)
  let Z : T ≃ OKey × LKey := (D.trans ((Equiv.refl LKey).prodCongr key)).trans (Equiv.prodComm _ _)
  let r (a : OKey) (l : LKey) := read (Z.symm (a,l))
  let value (a : OKey) (l : LKey) (w : cvqcPrivate4_Syn v) (b : Fin 14 → UseDecodedRecord)
      (y : cvqcPrivate4_Outcomes v split tracks R.π raw b) (decoded : Fin 11 → BellLabel) :=
    ∑ o, (r a l (Q.originalNodeOutsideBellSlice node (member j) split tracks R.π cap BF raw b
      q y (w+s.1) decoded d records (originalPlacedTailReports v cap F) N l ψ (word a)) o).re
  have hMean :
      (Fintype.card T : ℝ)⁻¹ * (∑ t : T, ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b, ∑ y, ∑ decoded,
        if keep (b,decoded) then value (Z t).1 (Z t).2 w b y decoded else 0) =
      (Fintype.card OKey : ℝ)⁻¹ * ∑ a : OKey, ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b, ∑ y, ∑ decoded,
        if keep (b,decoded) then (Fintype.card LKey : ℝ)⁻¹ * ∑ l : LKey, value a l w b y decoded else 0 := by
    rw [show Fintype.card T = Fintype.card (OKey × LKey) from Fintype.card_congr Z, Fintype.card_prod, Nat.cast_mul, mul_inv]
    let fn (a : OKey × LKey) := ∑ w ∈ nativeOriginalSyndromeAccept v R.π, ∑ b, ∑ y, ∑ decoded,
      if keep (b,decoded) then value a.1 a.2 w b y decoded else 0
    rw [show (∑ t : T, fn (Z t)) = ∑ a, fn a from Fintype.sum_equiv Z _ _ fun _ => rfl]
    simp only [Fintype.sum_prod_type,fn,mul_assoc]
    apply congrArg (fun t : ℝ => (Fintype.card OKey : ℝ)⁻¹ * t)
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun decoded _ => ?_
    by_cases h : keep (b,decoded) <;> simp only [h,if_true,if_false,mul_zero,Finset.sum_const_zero]
  have hBound := Q.originalNodeOutsideFirstHighReadout_le node (member j) split tracks cap F bad q s d
    (fun _ => aux) (fun _ => cc bad) (fun _ => opened) nodeOrder all outside advance hApart hAll hNext hRetired
    (fun _ => φ) (fun _ => hNorm) ξ G hWidth R.π hMagic.le high hFirst word (fun a => hOut (key.symm a)) r
    (fun a l => hRead (Z.symm (a,l))) keep hWord
  rw [← hChild] at hBound
  refine le_trans (le_of_eq ?_) hBound
  refine Eq.trans ?_ hMean
  apply congrArg ((_ : ℝ)⁻¹ * ·)
  refine Finset.sum_congr rfl fun t _ => ?_
  have hl : (Z t).2 = (D t).1 := rfl
  have ha : key.symm (Z t).1 = (D t).2 := key.symm_apply_apply _
  have ht : Z.symm ((Z t).1,(Z t).2) = t := Z.symm_apply_apply t
  simp only [value,r,word,ht]
  rw [hl,ha]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighOrderMean


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate5_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate5_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate5_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate5_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate5_Root {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate5_Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev cvqcPrivate5_Read (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) :=
  {j : Fin (14*59) // (nativeUsePacketOrder split j).1 ≠ bad} ⊕ (Fin 11 × Fin 2)
private abbrev cvqcPrivate5_Outcomes (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :=
  FutureUseOutcomes (nativeUseLayerGroupWidth v) (nativeUseLayerOriginalRawAt v split tr π raw b)
    (nativeUseLayerOriginalAcceptAt v split tr π raw b) 0 (14*10)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate5_Root R → CCZPublicMembers depth)
variable (j : cvqcPrivate5_Root R) (node : CCZTreeNode depth)

private abbrev cvqcPrivate5_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate5_Pads (lam : ℕ) (C : TargetCircuit) (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

private abbrev cvqcPrivate5_Order := Fin 14 → Fin 3 → Bool

/-- Average positive first-high continuation readers over the current
private original order while keeping the visible physical members.
The contribution has the one actual order cost and the same
unchecked original support bound. -/
theorem originalSelectedHighCell_orderMean_le {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate5_rank R j node) V x start gates reports split tracks lam C)
    (geometry : L.HasGeometry) (seed : cvqcPrivate5_Pads R member lam C (cvqcPrivate5_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate5_Root R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate5_Fresh v lam ambient C)
    (retired : cvqcPrivate5_Root R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate5_Root R → Fin (14^depth) → Bool)
    (hClear : R.OriginalCCZForestClearInvariant leaf (cvqcPrivate5_rank R j node) clear)
    (code : ∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π)
    (hOrder : ∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (hPlace : ∀ (i : cvqcPrivate5_Root R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u))
    (hFresh : ∀ a u, place (.inr a,u) = fresh (a,u))
    (F : NativePacketPathFields P.n) (q : cvqcPrivate5_Mask v) (s : cvqcPrivate5_Syn v × cvqcPrivate5_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Fin 14)
    (hBad : R.originalCCZNodeBadIndex leaf j node = some bad)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (opened : OriginalNodeOpenedKeys v)
    (nodeOrder : Fin 14 → Fin 3 → Bool) (high : cvqcPrivate5_Read split bad)
    (hFirst : firstOneBadHighRead v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) = some high)
    (hWidth : ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take (V.msgBound x)).length)
    (read : cvqcPrivate5_Order → cvqcPrivate5_Pads R member lam C (cvqcPrivate5_rank R j node+1) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (hRead : ∀ o p (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ), ρ.PosSemidef → (∑ u, (read o p ρ u).re) ≤ ρ.trace.re) :
    let k := cvqcPrivate5_rank R j node
    let cap := V.msgBound x
    let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
    let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
    let outside := R.originalCCZForestPlaceOn place J
    let advance := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C (k+1) member)
    let ξ := R.originalCCZForestExterior all retired blank
    let p := Q.fullBankPlace node (member j)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let out := pureNodeOutside R member j node L seed hSlots clear order fresh retired blank
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let BF := originalNodeFieldSuffix F 143
    let cc (a : Fin 14) := clear j (node.childSource a)
    let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, cc i (a i)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let N := Q.originalNodeCompressedCiphertextOperator node (member j) split tracks cap F q s d
      (Q.originalNodeEncoderOuter node (member j) split tracks F G)
    let support := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) high
    letI : Fintype (cvqcPrivate5_Pads R member lam C (k+1)) := Fintype.ofFinite _
    (∀ z : Qubits ambient, ξ (ambientPacketBasis all z).2 = (∏ i : cvqcPrivate5_Root R, retired i z) * blank z) →
    (∀ a, SupportedAwayFrom (Set.range p) (out a)) →
    Disjoint (Set.range p) (Set.range outside) →
    Set.range all = Set.range p ∪ Set.range outside →
    Set.range advance = Set.range (Q.originalNodeDecoderActivePlace node (member j)) ∪ Set.range outside →
    (∀ z ∈ node.retiredNodePackets (member j), ∀ u, Q.place (z,u) ∉ Set.range advance) →
    (Fintype.card cvqcPrivate5_Order : ℝ)⁻¹ * ((Fintype.card (cvqcPrivate5_Pads R member lam C (k+1)) : ℝ)⁻¹ *
      ∑ o : cvqcPrivate5_Order, ∑ t : cvqcPrivate5_Pads R member lam C (k+1), ∑ u,
        (Q.originalNodePauliReadout node (member j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
          (fun b => ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)) u).re) ≤
      (Fintype.card cvqcPrivate5_Order : ℝ)⁻¹ *
      (if support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) high).unchecked then
        ∑ i : cvqcPrivate5_Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (member j) split tracks cap F q s d all advance ξ G i l
      else 0) := by
  intro k cap J all outside advance ξ p D out raw BF cc ψ records N support
  letI : Fintype (cvqcPrivate5_Pads R member lam C (k+1)) := Fintype.ofFinite _
  intro hξ hOut hApart hAll hNext hRetired
  let traceRead : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Unit → ℂ) :=
    LinearMap.pi fun _ => Matrix.traceLinearMap (Qubits P.n) ℂ ℂ
  have hTrace (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) : (∑ u : Unit, (traceRead ρ u).re) = ρ.trace.re := by
    simp only [traceRead,Fintype.sum_unique,LinearMap.pi_apply,Matrix.traceLinearMap_apply]
  have hBound := originalSelectedHighCell_read_le R member j node Q L geometry seed hSlots clear order fresh retired blank
    leaf hClear code hOrder place hPlace hFresh F q s d G bad hBad aux opened nodeOrder high hFirst hWidth
    (fun _ => True) (fun _ => traceRead) (fun _ ρ _ => (hTrace ρ).le) hξ hOut hApart hAll hNext hRetired
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hBound
  rw [Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun t _ => ?_
  refine (Q.originalNodePauliReadout_orderTrace_le node (member j) split tracks R.π cap F q s d G (D t).1 ψ
    (out (D t).2) (fun o => read o t) (fun o => hRead o t)).trans_eq ?_
  simp only [if_true,hTrace,cap,D,ψ,out,cc]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleBudget


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate6_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate6_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate6_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate6_Roots R → Fin (14^depth) → Bool
private abbrev cvqcPrivate6_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate6_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate6_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate6_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate6_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate6_Fresh (v lam ambient : ℕ) (C : TargetCircuit) :=
  TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun v depth ambient)
variable (P : Prover) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)

attribute [local irreducible] refMass originalCCZForestReference originalNodeFrontierAmbientOperator originalCCZNodeRetainedOperator

/-- The common original reference mass on the chosen physical cut. -/
def originalCCZForestVisibleBudget
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (k : ℕ) (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) : ℝ :=
  refMass (R.originalCCZForestReference
    (R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k state.member)) state.retired blank) state.operator

/-- At a fixed original disclosed member the sum of the exact next
reference charges over literal replies and Pauli records conserves the
incoming visible physical reference. -/
theorem originalCCZForestVisibleBudget_step
    (fresh : cvqcPrivate6_Fresh v lam ambient C)
    (hFresh : ∀ i : cvqcPrivate6_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (j : cvqcPrivate6_Roots R) (node : CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) (pick : cvqcPrivate6_Pick) :
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := start+k*cvqcPrivate6_Rounds
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let members := currentMember R state.member j node pick
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
    let hk := (R.literalForestNodeEquiv (j,node)).isLt
    (∀ i : cvqcPrivate6_Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) →
    SupportedAwayFrom (Set.range all) blank →
    clock+154 ≤ P.steps.length →
    (∑ raw : Path P clock cvqcPrivate6_Rounds, ∑ q : cvqcPrivate6_Mask v, ∑ s : cvqcPrivate6_Syn v × cvqcPrivate6_Syn v, ∑ d : OriginalDecoderPauliTape v,
      ∑ i : cvqcPrivate6_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : cvqcPrivate6_Alt v,
        let next := originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state (raw,pick,q,s,d,i,l,a)
        R.originalCCZForestVisibleBudget P geom (k+1) next blank) =
      R.originalCCZForestVisibleBudget P geom k state blank := by
  intro k clock geom members all hk hRet hBlank hLen
  let Q := (R.rootAt j).layout
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) members j node
  let future := R.originalCCZForestPlaceOn geom J
  let advance := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let ξ := R.originalCCZForestExterior all state.retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks clock gates reports cap
  let fields (raw : Path P clock cvqcPrivate6_Rounds) := NativePacketPathFields.adaptive P cmd clock cvqcPrivate6_Rounds raw state.prior
  have chart (i : cvqcPrivate6_Roots R) : (R.originalCCZReplayBlock B hJobs i).place = (R.rootAt i).layout.place :=
    (R.originalCCZReplayBlock B hJobs i).place_eq_of_roster (R.rootAt i).layout
      ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt i).jobsEq)).trans (hRoster.trans (R.rootAt i).rosterEq.symm))
  have hb : (R.originalCCZReplayBlock B hJobs j).fullBankPlace node (members j) = Q.fullBankPlace node (members j) := by
    unfold fullBankPlace Q
    rw [chart j]
  have ha : (R.originalCCZReplayBlock B hJobs j).originalNodeDecoderActivePlace node (members j) =
      Q.originalNodeDecoderActivePlace node (members j) := by
    unfold originalNodeDecoderActivePlace Q
    rw [chart j]
  have ⟨hApart,hAll⟩ := R.originalCCZForestPlaceOn_cut B hJobs hRoster fresh hFresh members j node
  have ⟨hNext,hRetired⟩ := R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh members j node
  rw [hb] at hApart hAll
  rw [ha] at hNext
  rw [chart j] at hRetired
  have hPast := currentMember_past R state.member j node pick
  have hRet' (i : cvqcPrivate6_Roots R) : (R.originalCCZReplayBlock B hJobs i).TreeResidueSupported (members i)
      (R.originalCCZTreePrefix k i) (state.retired i) := by
    simpa only [TreeResidueSupported,RetiredAgree,chart i] using
      R.originalCCZForestResidue_of_pastMembers k state.member members hPast i (state.retired i) (hRet i)
  have hξ : ∀ x : Qubits ambient, ξ (ambientPacketBasis all x).2 =
      (∏ i : cvqcPrivate6_Roots R, state.retired i x) * blank x :=
    R.originalCCZForestExterior_at B hJobs hRoster fresh hFresh k hk.le members state.retired blank hRet' hBlank
  have hSum := Q.originalNodeLiteralPlacedCharge_total node (members j) split tracks P cmd clock cap state.prior hLen
    all future advance hApart hAll hNext hRetired ξ state.operator
  have hAddress : R.literalForestNodeEquiv.symm ⟨k,hk⟩ = (j,node) :=
    R.literalForestNodeEquiv.symm_apply_apply (j,node)
  calc
    _ = ∑ raw : Path P clock cvqcPrivate6_Rounds, ∑ q : cvqcPrivate6_Mask v, ∑ s : cvqcPrivate6_Syn v × cvqcPrivate6_Syn v, ∑ d : OriginalDecoderPauliTape v,
        ∑ i : cvqcPrivate6_Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap (fields raw) q s d all advance ξ state.operator i l := by
      refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun d _ => ?_
      have hCell (i : cvqcPrivate6_Inactive v) (l : SyndromeRetiredBank v) (a : cvqcPrivate6_Alt v) :=
        congrArg (fun address => R.originalCCZForestVisibleBudget P geom (k+1)
          (originalCCZForestVisibleAt split tracks start gates reports cap leaf k address state (raw,pick,q,s,d,i,l,a)) blank) hAddress
      refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun a _ => hCell i l a) ?_
      simp only [originalCCZForestVisibleAt,originalCCZForestVisibleBudget]
      exact R.originalCCZForestLowCharge_eq members j node Q split tracks cap (fields raw) q s d
        all future advance hApart hAll hNext hRetired state.retired blank state.operator (R.originalCCZNodeBadIndex leaf j node) hξ
    _ = refMass (R.originalCCZForestReference all state.retired blank) state.operator := by
      unfold originalCCZForestReference
      exact hSum
    _ = _ := by
      have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member members hPast
      exact congrArg (fun S => refMass (R.originalCCZForestReference (R.originalCCZForestPlaceOn geom S) state.retired blank)
        state.operator) hSlots.symm

/-- The uniform original order cost per fixed disclosed member makes
the exact visible reference charges a single incoming trace budget. -/
theorem originalCCZForestVisibleBudget_orderMean
    (fresh : cvqcPrivate6_Fresh v lam ambient C)
    (hFresh : ∀ i : cvqcPrivate6_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start gates reports cap : ℕ) (leaf : cvqcPrivate6_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) :
    let clock := start+k*cvqcPrivate6_Rounds
    let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
    let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k state.member)
    (∀ i : cvqcPrivate6_Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) →
    SupportedAwayFrom (Set.range all) blank →
    clock+154 ≤ P.steps.length →
    (Fintype.card cvqcPrivate6_Pick : ℝ)⁻¹ * (∑ cell : OriginalCCZVisibleCell v P start k,
      R.originalCCZForestVisibleBudget P geom (k+1)
        (originalCCZForestVisibleStep split tracks start gates reports cap leaf k hk state cell) blank) =
      R.originalCCZForestVisibleBudget P geom k state blank := by
  intro clock geom all hRet hBlank hLen
  obtain ⟨⟨j,node⟩,hr⟩ := R.literalForestNodeEquiv.surjective ⟨k,hk⟩
  have hk' : (R.literalForestNodeEquiv (j,node)).val = k := congrArg Fin.val hr
  subst k
  let k := (R.literalForestNodeEquiv (j,node)).val
  let f (a : OriginalCCZVisibleCell v P start k) :=
    R.originalCCZForestVisibleBudget P geom (k+1)
      (originalCCZForestVisibleStep split tracks start gates reports cap leaf k (R.literalForestNodeEquiv (j,node)).isLt state a) blank
  have hFixed (pick : cvqcPrivate6_Pick) := R.originalCCZForestVisibleBudget_step P B hJobs hRoster fresh hFresh
    split tracks start gates reports cap leaf j node state blank pick hRet
  have hAll (pick : cvqcPrivate6_Pick) : (∑ raw : Path P clock cvqcPrivate6_Rounds, ∑ q : cvqcPrivate6_Mask v, ∑ s : cvqcPrivate6_Syn v × cvqcPrivate6_Syn v, ∑ d : OriginalDecoderPauliTape v,
      ∑ i : cvqcPrivate6_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : cvqcPrivate6_Alt v, f (raw,pick,q,s,d,i,l,a)) =
      R.originalCCZForestVisibleBudget P geom k state blank := by
    apply hFixed pick _ hLen
    have hslots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member
      (currentMember R state.member j node pick) (currentMember_past R state.member j node pick)
    rw [← hslots]
    exact hBlank
  have hf : (∑ a : OriginalCCZVisibleCell v P start k, f a) = ∑ pick : cvqcPrivate6_Pick,
      ∑ raw : Path P clock cvqcPrivate6_Rounds, ∑ q : cvqcPrivate6_Mask v, ∑ s : cvqcPrivate6_Syn v × cvqcPrivate6_Syn v, ∑ d : OriginalDecoderPauliTape v,
        ∑ i : cvqcPrivate6_Inactive v, ∑ l : SyndromeRetiredBank v, ∑ a : cvqcPrivate6_Alt v, f (raw,pick,q,s,d,i,l,a) := by
    unfold OriginalCCZVisibleCell
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  change (Fintype.card cvqcPrivate6_Pick : ℝ)⁻¹ * (∑ a, f a) = _
  rw [hf]
  simp only [hAll,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  have hCard : (Fintype.card cvqcPrivate6_Pick : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc,inv_mul_cancel₀ hCard,one_mul]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOrderWindow


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

private abbrev cvqcPrivate7_Order := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate7_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate7_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

/-- Convert the original preparation order field into one chronological
private control table per literal forest node. -/
def originalCCZForestChronologicalOrders {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C) :
    (OriginalForestOrderControl lam C → Bool) ≃ (Fin R.nodes → cvqcPrivate7_Order) :=
  let E := ((targetOriginalCCZRootEquiv R hJobs).prodCongr (Equiv.refl (CCZTreeNode (cvqcPrivate7_D lam C)))).trans R.literalForestNodeEquiv
  let K : OriginalForestOrderControl lam C ≃ Fin R.nodes × Fin 14 × Fin 3 :=
    (Equiv.prodAssoc _ _ _).symm.trans (E.prodCongr (Equiv.refl _))
  (Equiv.arrowCongr K (Equiv.refl Bool)).trans ((Equiv.curry _ _ _).trans
    (Equiv.arrowCongr (Equiv.refl _) (Equiv.curry _ _ _)))

theorem originalCCZForestChronologicalOrders_at {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (a : OriginalForestOrderControl lam C → Bool) (j : TargetCCZIndex lam C) (n : CCZTreeNode (cvqcPrivate7_D lam C))
    (i : Fin 14) (g : Fin 3) :
    R.originalCCZForestChronologicalOrders hJobs a (R.literalForestNodeEquiv (targetOriginalCCZRootEquiv R hJobs j,n)) i g =
      a (j,n,i,g) := by
  let E := ((targetOriginalCCZRootEquiv R hJobs).prodCongr (Equiv.refl (CCZTreeNode (cvqcPrivate7_D lam C)))).trans R.literalForestNodeEquiv
  let K : OriginalForestOrderControl lam C ≃ Fin R.nodes × Fin 14 × Fin 3 :=
    (Equiv.prodAssoc _ _ _).symm.trans (E.prodCongr (Equiv.refl _))
  change a (K.symm (K (j,n,i,g))) = _
  rw [K.symm_apply_apply]

private def cvqcPrivate7_orderWindowIndex {n k : ℕ} (hk : k < n) : Fin k ⊕ (Unit ⊕ Fin (n-(k+1))) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl (Fin k)) ((Equiv.sumCongr (Equiv.ofUnique Unit (Fin 1))
    (Equiv.refl (Fin (n-(k+1))))).trans finSumFinEquiv)).trans
      (finSumFinEquiv.trans (finCongr (by omega)))

/-- At any literal forest clock the prior, current, and future order
words are independent coordinates of the original uniform field. -/
def originalCCZForestOrderWindow {n k : ℕ} (hk : k < n) :
    (Fin n → cvqcPrivate7_Order) ≃ (Fin k → cvqcPrivate7_Order) × cvqcPrivate7_Order × (Fin (n-(k+1)) → cvqcPrivate7_Order) :=
  ((Equiv.arrowCongr (cvqcPrivate7_orderWindowIndex hk).symm (Equiv.refl cvqcPrivate7_Order)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.funUnique Unit cvqcPrivate7_Order) (Equiv.refl _))))

theorem originalCCZForestOrderWindow_past {n k : ℕ} (hk : k < n) (a : Fin n → cvqcPrivate7_Order) (i : Fin k) :
    (originalCCZForestOrderWindow hk a).1 i = a ⟨i.val,i.isLt.trans hk⟩ := by
  change a (cvqcPrivate7_orderWindowIndex hk (.inl i)) = _
  rfl

theorem originalCCZForestOrderWindow_current {n k : ℕ} (hk : k < n) (a : Fin n → cvqcPrivate7_Order) :
    (originalCCZForestOrderWindow hk a).2.1 = a ⟨k,hk⟩ := by
  change a (cvqcPrivate7_orderWindowIndex hk (.inr (.inl ()))) = _
  change a ⟨k+(0 : ℕ),_⟩ = _
  rfl

theorem originalCCZForestOrderWindow_future {n k : ℕ} (hk : k < n) (a : Fin n → cvqcPrivate7_Order) (i : Fin (n-(k+1))) :
    (originalCCZForestOrderWindow hk a).2.2 i = a ⟨k+1+i.val,by omega⟩ := by
  change a (cvqcPrivate7_orderWindowIndex hk (.inr (.inr i))) = _
  exact congrArg a (Fin.ext (Nat.add_assoc _ _ _).symm)

/-- Replacing the current control order preserves every earlier or
later chronological order coordinate. -/
theorem originalCCZForestOrderWindow_symm_eq_off_current {n k : ℕ} (hk : k < n)
    (p : Fin k → cvqcPrivate7_Order) (o o' : cvqcPrivate7_Order) (f : Fin (n-(k+1)) → cvqcPrivate7_Order)
    (i : Fin n) (hi : i.val ≠ k) :
    (originalCCZForestOrderWindow hk).symm (p,o,f) i = (originalCCZForestOrderWindow hk).symm (p,o',f) i := by
  let E := originalCCZForestOrderWindow hk
  by_cases hp : i.val < k
  · let a : Fin k := ⟨i.val,hp⟩
    have hf (u : cvqcPrivate7_Order) : E.symm (p,u,f) i = p a := by
      have h := originalCCZForestOrderWindow_past hk (E.symm (p,u,f)) a
      change (E (E.symm (p,u,f))).1 a = E.symm (p,u,f) i at h
      simpa only [E.apply_symm_apply] using h.symm
    exact (hf o).trans (hf o').symm

  · let a : Fin (n-(k+1)) := ⟨i.val-(k+1),by have := i.isLt; omega⟩
    have hIndex : (⟨k+1+a.val,by have := a.isLt; omega⟩ : Fin n) = i := by
      apply Fin.ext
      dsimp [a]
      omega
    have hf (u : cvqcPrivate7_Order) : E.symm (p,u,f) i = f a := by
      have h := originalCCZForestOrderWindow_future hk (E.symm (p,u,f)) a
      change (E (E.symm (p,u,f))).2.2 a = _ at h
      simpa only [E.apply_symm_apply,hIndex] using h.symm
    exact (hf o).trans (hf o').symm

/-- Altering one literal control order affects only the corresponding
job addresses in the original decoded preparation tape. -/
theorem originalCCZForestDecodedOrderWindow_eq_off_current {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < R.nodes) (p : Fin k → cvqcPrivate7_Order) (o o' : cvqcPrivate7_Order) (f : Fin (R.nodes-(k+1)) → cvqcPrivate7_Order)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (j : Fin (protocolPreparationJobs lam C).length) :
    let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    let M := originalForestTargetDecodedOrderFields lam C
    let F (u : cvqcPrivate7_Order) := (R.originalCCZForestChronologicalOrders hJobs).symm ((originalCCZForestOrderWindow hk).symm (p,u,f))
    (∀ i g, j.val ≠ cczUseControlJob (firstNodeJob (R.rootAt address.1).before address.2) i g) →
    M.symm (F o,target,other) j = M.symm (F o',target,other) j := by
  intro address M F hOff
  apply originalForestTargetDecodedOrderFields_eq_at
  rintro ⟨a,n,i,g⟩ hAddr
  let E := R.originalCCZForestChronologicalOrders hJobs
  let r := R.literalForestNodeEquiv (targetOriginalCCZRootEquiv R hJobs a,n)
  have hr : r.val ≠ k := by
    intro hr
    have he : (targetOriginalCCZRootEquiv R hJobs a,n) = address :=
      R.literalForestNodeEquiv.injective ((Fin.ext hr).trans (R.literalForestNodeEquiv.apply_symm_apply _).symm)
    apply hOff i g
    have hCurrent := congrArg (fun q : Fin (cczRootJobIndices R.jobs).length × CCZTreeNode (cvqcPrivate7_D lam C) =>
      cczUseControlJob (firstNodeJob (R.rootAt q.1).before q.2) i g) he
    exact (congrArg Fin.val hAddr).symm.trans ((originalForestCCZOrderJob_native R hJobs a n i g).symm.trans hCurrent)
  have hValue (u : cvqcPrivate7_Order) : F u (a,n,i,g) = (originalCCZForestOrderWindow hk).symm (p,u,f) r i g := by
    have h := R.originalCCZForestChronologicalOrders_at hJobs (F u) a n i g
    change (E (E.symm ((originalCCZForestOrderWindow hk).symm (p,u,f)))) r i g = _ at h
    simpa only [E.apply_symm_apply] using h.symm
  rw [hValue,hValue,originalCCZForestOrderWindow_symm_eq_off_current hk p o o' f r hr]

/-- The reassembled current order field is exactly what the actual
controller reads at this chronological node. -/
theorem originalCCZForestDecodedOrderWindow_current {lam ambient : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < R.nodes) (p : Fin k → cvqcPrivate7_Order) (o : cvqcPrivate7_Order) (f : Fin (R.nodes-(k+1)) → cvqcPrivate7_Order)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : Fin 14) (g : Fin 3) :
    let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
    let M := originalForestTargetDecodedOrderFields lam C
    let F := (R.originalCCZForestChronologicalOrders hJobs).symm ((originalCCZForestOrderWindow hk).symm (p,o,f))
    (List.ofFn (M.symm (F,target,other))).getD
      (cczUseControlJob (firstNodeJob (R.rootAt address.1).before address.2) i g) false = o i g := by
  intro address M F
  let j := (targetOriginalCCZRootEquiv R hJobs).symm address.1
  let t := originalForestCCZOrderJob lam C (j,address.2,i,g)
  let coord := (originalCCZForestOrderWindow hk).symm (p,o,f)
  have hj : targetOriginalCCZRootEquiv R hJobs j = address.1 := (targetOriginalCCZRootEquiv R hJobs).apply_symm_apply _
  have ha := originalForestCCZOrderJob_native R hJobs j address.2 i g
  rw [hj] at ha
  rw [ha]
  change (List.ofFn (M.symm (F,target,other))).getD t.val false = _
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact t.isLt),List.getElem_ofFn]
  have hKey := (originalForestTargetDecodedOrderFields_reads lam C (M.symm (F,target,other))).1 (j,address.2,i,g)
  rw [show originalForestTargetDecodedOrderFields lam C (M.symm (F,target,other)) = (F,target,other) from M.apply_symm_apply _] at hKey
  change F (j,address.2,i,g) = M.symm (F,target,other) t at hKey
  rw [← hKey]
  have hr : R.literalForestNodeEquiv (targetOriginalCCZRootEquiv R hJobs j,address.2) = ⟨k,hk⟩ := by
    rw [hj]
    exact R.literalForestNodeEquiv.apply_symm_apply _
  have hi := R.originalCCZForestChronologicalOrders_at hJobs F j address.2 i g
  rw [hr] at hi
  have hOrder : R.originalCCZForestChronologicalOrders hJobs F = coord := (R.originalCCZForestChronologicalOrders hJobs).apply_symm_apply _
  rw [hOrder] at hi
  have hCoord := originalCCZForestOrderWindow_current hk coord
  rw [show originalCCZForestOrderWindow hk coord = (p,o,f) from (originalCCZForestOrderWindow hk).apply_symm_apply _] at hCoord
  exact hi.symm.trans (congrFun (congrFun hCoord.symm i) g)
/-- The original finite tape mean over a literal window can retain an
arbitrary dependence on each of the three independent order fields. -/
theorem originalCCZForestOrderWindow_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {n k : ℕ} (hk : k < n) (read : (Fin k → cvqcPrivate7_Order) → cvqcPrivate7_Order → (Fin (n-(k+1)) → cvqcPrivate7_Order) → Y) :
    let E := originalCCZForestOrderWindow hk
    (Fintype.card (Fin n → cvqcPrivate7_Order) : ℂ)⁻¹ • ∑ a : Fin n → cvqcPrivate7_Order, read (E a).1 (E a).2.1 (E a).2.2 =
      ((Fintype.card cvqcPrivate7_Order : ℂ)⁻¹)^k • ∑ p : Fin k → cvqcPrivate7_Order,
        (Fintype.card cvqcPrivate7_Order : ℂ)⁻¹ • ∑ o : cvqcPrivate7_Order,
          (Fintype.card (Fin (n-(k+1)) → cvqcPrivate7_Order) : ℂ)⁻¹ • ∑ f, read p o f := by
  intro E
  let f (q : (Fin k → cvqcPrivate7_Order) × cvqcPrivate7_Order × (Fin (n-(k+1)) → cvqcPrivate7_Order)) := read q.1 q.2.1 q.2.2
  change (Fintype.card (Fin n → cvqcPrivate7_Order) : ℂ)⁻¹ • (∑ a : Fin n → cvqcPrivate7_Order, f (E a)) = _
  rw [E.sum_comp f,Fintype.card_congr E,Fintype.card_prod,Fintype.card_prod,Fintype.sum_prod_type]
  simp only [f,Nat.cast_mul,mul_inv,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,smul_smul,Finset.smul_sum,
    Fintype.sum_prod_type]

/-- A fixed visible and clear prefix determines its recovered past
orders. The accepted weights can still depend on unopened orders.
Their pointwise order-independent envelope controls the current mean. -/
theorem originalCCZForestHighOrderEnvelope_le {H : Type*} [Fintype H] {n k : ℕ} (hk : k < n)
    (recover : H → (Fin k → cvqcPrivate7_Order)) (weight bound : H → ℝ)
    (actualWeight read : H → (Fin n → cvqcPrivate7_Order) → ℝ)
    (hWeight : ∀ h, 0 ≤ weight h)
    (hDom : ∀ h a, actualWeight h a ≤ weight h)
    (hRead : ∀ h a, 0 ≤ read h a)
    (hCurrent : ∀ (h : H) (f : Fin (n-(k+1)) → cvqcPrivate7_Order),
      (Fintype.card cvqcPrivate7_Order : ℝ)⁻¹ * ∑ o : cvqcPrivate7_Order,
        read h ((originalCCZForestOrderWindow hk).symm (recover h,o,f)) ≤ bound h) :
    (Fintype.card (Fin n → cvqcPrivate7_Order) : ℝ)⁻¹ * (∑ a : Fin n → cvqcPrivate7_Order, ∑ h : H,
      if (originalCCZForestOrderWindow hk a).1 = recover h then actualWeight h a * read h a else 0) ≤
      ((Fintype.card cvqcPrivate7_Order : ℝ)⁻¹)^k * ∑ h, weight h * bound h := by
  let E := originalCCZForestOrderWindow hk
  let T := Fin (n-(k+1)) → cvqcPrivate7_Order
  let r (h : H) (a : (Fin k → cvqcPrivate7_Order) × cvqcPrivate7_Order × T) := read h (E.symm a)
  let f (a : (Fin k → cvqcPrivate7_Order) × cvqcPrivate7_Order × T) := ∑ h : H,
    if a.1 = recover h then actualWeight h (E.symm a) * r h a else 0
  let c := (Fintype.card cvqcPrivate7_Order : ℝ)⁻¹
  let t := (Fintype.card T : ℝ)⁻¹
  have ht : t * (Fintype.card T : ℝ) = 1 := inv_mul_cancel₀ (by positivity : (Fintype.card T : ℝ) ≠ 0)
  have hSum : (∑ a : Fin n → cvqcPrivate7_Order, ∑ h : H,
      if (E a).1 = recover h then actualWeight h a * read h a else 0) = ∑ a, f a := by
    have he := E.sum_comp f
    simpa only [f,r,E.symm_apply_apply] using he
  have hCard : (Fintype.card (Fin n → cvqcPrivate7_Order) : ℝ)⁻¹ = c^k * t * c := by
    rw [Fintype.card_congr E,Fintype.card_prod,Fintype.card_prod]
    simp only [Nat.cast_mul,mul_inv,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow,c,t,T]
    ring
  have hTerm (h : H) (p : Fin k → cvqcPrivate7_Order) (o : cvqcPrivate7_Order) (a : T) :
      (if p = recover h then actualWeight h (E.symm (p,o,a)) * r h (p,o,a) else 0) ≤
        if p = recover h then weight h * r h (p,o,a) else 0 := by
    split
    · exact mul_le_mul_of_nonneg_right (hDom h _) (hRead h _)
    · exact le_rfl
  have hElim (h : H) (o : cvqcPrivate7_Order) (a : T) :
      (∑ p : Fin k → cvqcPrivate7_Order, if p = recover h then weight h * r h (p,o,a) else 0) =
        weight h * r h (recover h,o,a) := by simp
  calc
    _ = c^k * t * c * ∑ p : Fin k → cvqcPrivate7_Order, ∑ o : cvqcPrivate7_Order, ∑ a : T, ∑ h : H,
          if p = recover h then actualWeight h (E.symm (p,o,a)) * r h (p,o,a) else 0 := by
      rw [hCard,hSum]
      simp only [f,Fintype.sum_prod_type]
    _ ≤ c^k * t * c * ∑ p : Fin k → cvqcPrivate7_Order, ∑ o : cvqcPrivate7_Order, ∑ a : T, ∑ h : H,
          if p = recover h then weight h * r h (p,o,a) else 0 := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c,t]; positivity)
      exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun h _ => hTerm h p o a
    _ = c^k * (t * ∑ a : T, ∑ h : H, weight h * (c * ∑ o : cvqcPrivate7_Order, r h (recover h,o,a))) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → cvqcPrivate7_Order)))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → cvqcPrivate7_Order))),hElim]
      rw [Finset.sum_comm (s := (Finset.univ : Finset cvqcPrivate7_Order))]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset cvqcPrivate7_Order)),← Finset.mul_sum]
      have hf : (∑ a : T, ∑ h : H, weight h * (c * ∑ o : cvqcPrivate7_Order, r h (recover h,o,a))) =
          c * (∑ a : T, ∑ h : H, weight h * ∑ o : cvqcPrivate7_Order, r h (recover h,o,a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun h _ => mul_left_comm _ _ _
      rw [hf]
      ring
    _ ≤ c^k * (t * ∑ _ : T, ∑ h : H, weight h * bound h) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
      apply mul_le_mul_of_nonneg_left _ (by dsimp [t]; positivity)
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_left (hCurrent h a) (hWeight h)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc t,ht,one_mul,c]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighPrefixBudget


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate8_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate8_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate8_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate8_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate8_Roots R → Fin (14^depth) → Bool
private abbrev cvqcPrivate8_Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient
private abbrev cvqcPrivate8_Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun v depth ambient)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : cvqcPrivate8_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
variable (geom : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient) (blank : QState ambient)

/-- Each literal forest cut keeps retired factors supported on exactly
its consumed original wires, and its occupied blank factor away from the live wires. -/
theorem originalCCZForestVisibleState_supported
    (hRetired : ∀ i : cvqcPrivate8_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom
      (Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (k : ℕ) (hk : k ≤ R.nodes) (p : cvqcPrivate8_Visible v P start k) :
    let state := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    (∀ i : cvqcPrivate8_Roots R, (R.rootAt i).layout.TreeResidueSupported (state.member i)
      (R.originalCCZTreePrefix k i) (state.retired i)) ∧
    SupportedAwayFrom (Set.range (R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k state.member))) blank := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact ⟨hRetired,hBlank⟩
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    have ht : k < R.nodes := hk
    obtain ⟨hRet,hB⟩ := ih ht.le p
    let state := originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p
    simp only [originalCCZForestVisibleState,dif_pos ht]
    refine ⟨originalCCZForestVisibleStep_retired split tracks start gates reports cap leaf k ht state a hRet,?_⟩
    apply hB.of_subset
    apply R.originalCCZForestPlaceOn_mono geom
    simpa only [dif_pos ht] using originalCCZForestVisibleStep_live_subset (lam := lam) (C := C)
      split tracks start gates reports cap leaf k ht state a

/-- The original visible reference multiplied by the uniform cost of
its consumed private control orders. Once a node clock is unavailable,
there is no genuine continuation budget beyond that clock. -/
def originalCCZForestHighPrefixBudget (k : ℕ) (p : cvqcPrivate8_Visible v P start k) : ℝ :=
  if k ≤ R.nodes ∧ (k = 0 ∨ start+k*cvqcPrivate8_Rounds ≤ P.steps.length) then
    ((Fintype.card cvqcPrivate8_Pick : ℝ)⁻¹)^k * R.originalCCZForestVisibleBudget P geom k
      (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p) blank
  else 0

/-- Reference masses stay nonnegative on the original physical cut. -/
theorem originalCCZForestVisibleBudget_nonneg (k : ℕ) (state : R.OriginalCCZForestVisibleState P) :
    0 ≤ R.originalCCZForestVisibleBudget P geom k state blank := by
  unfold originalCCZForestVisibleBudget originalCCZForestReference
  apply (Complex.nonneg_iff.mp ?_).1
  apply Matrix.PosSemidef.trace_nonneg
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.PosSemidef.submatrix
  exact liveReference_pos _ (Matrix.posSemidef_vecMulVec_self_star _)

theorem originalCCZForestHighPrefixBudget_nonneg (k : ℕ) (p : cvqcPrivate8_Visible v P start k) :
    0 ≤ R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial geom blank k p := by
  unfold originalCCZForestHighPrefixBudget
  split
  · exact mul_nonneg (by positivity) (R.originalCCZForestVisibleBudget_nonneg geom blank k _)
  · exact le_rfl

variable (B : TargetAcceptedLayout v depth ambient lam C) (hJobs : R.jobs = protocolPreparationJobs lam C)
variable (hRoster : B.roster = R.roster) (fresh : cvqcPrivate8_Fresh v lam ambient C)
variable (hFresh : ∀ i : cvqcPrivate8_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))

private abbrev cvqcPrivate8_chart := R.originalCCZForestPlace B hJobs hRoster fresh hFresh

/-- The original chronological visible prefixes share one incoming
reference budget, with missing final Bell replies stopping the budget. -/
theorem originalCCZForestHighPrefixBudget_step
    (hRetired : ∀ i : cvqcPrivate8_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom
      (Set.range (R.originalCCZForestPlaceOn (cvqcPrivate8_chart R B hJobs hRoster fresh hFresh)
        (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (k : ℕ) (p : cvqcPrivate8_Visible v P start k) :
    let budget := R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial
      (cvqcPrivate8_chart R B hJobs hRoster fresh hFresh) blank
    (∑ a : OriginalCCZVisibleCell v P start k, budget (k+1) (p,a)) ≤ budget k p := by
  intro budget
  let geom := cvqcPrivate8_chart R B hJobs hRoster fresh hFresh
  by_cases hNext : k+1 ≤ R.nodes ∧ start+(k+1)*cvqcPrivate8_Rounds ≤ P.steps.length
  · have hk : k < R.nodes := hNext.1
    have hLen : start+k*cvqcPrivate8_Rounds+154 ≤ P.steps.length := by
      rw [Nat.add_mul,one_mul,← Nat.add_assoc] at hNext
      exact hNext.2
    have hNow : k ≤ R.nodes ∧ (k = 0 ∨ start+k*cvqcPrivate8_Rounds ≤ P.steps.length) :=
      ⟨hk.le,Or.inr ((Nat.le_add_right _ _).trans hLen)⟩
    have hNext' : k+1 ≤ R.nodes ∧ (k+1 = 0 ∨ start+(k+1)*cvqcPrivate8_Rounds ≤ P.steps.length) :=
      ⟨hNext.1,Or.inr hNext.2⟩
    have ⟨hRet,hB⟩ := R.originalCCZForestVisibleState_supported split tracks start gates reports cap leaf initial geom blank
      hRetired hBlank k hk.le p
    have hMean := R.originalCCZForestVisibleBudget_orderMean P B hJobs hRoster fresh hFresh
      split tracks start gates reports cap leaf k hk
      (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p) blank hRet hB hLen
    simp only [budget,originalCCZForestHighPrefixBudget,if_pos hNow,if_pos hNext',
      originalCCZForestVisibleState,dif_pos hk,← Finset.mul_sum,pow_succ,mul_assoc,cvqcPrivate8_chart,hMean,le_refl]
  · have hNext' : ¬(k+1 ≤ R.nodes ∧ (k+1 = 0 ∨ start+(k+1)*cvqcPrivate8_Rounds ≤ P.steps.length)) := by
      simpa only [Nat.succ_ne_zero,false_or] using hNext
    simp only [budget,originalCCZForestHighPrefixBudget,if_neg hNext',Finset.sum_const_zero]
    exact R.originalCCZForestHighPrefixBudget_nonneg split tracks start gates reports cap leaf initial geom blank k p

/-- The first-high charges at all original reply clocks are drawn from
one starting physical reference. Each local charge already includes
its current order average. -/
theorem originalCCZForestHighPrefixAccepted_le {O : Type*} [Fintype O]
    (hRetired : ∀ i : cvqcPrivate8_Roots R, (R.rootAt i).layout.TreeResidueSupported (initial.member i)
      (R.originalCCZTreePrefix 0 i) (initial.retired i))
    (hBlank : SupportedAwayFrom
      (Set.range (R.originalCCZForestPlaceOn (cvqcPrivate8_chart R B hJobs hRoster fresh hFresh)
        (R.originalCCZForestSlots lam C 0 initial.member))) blank)
    (high : (k : ℕ) → cvqcPrivate8_Visible v P start k → O → ℝ)
    (hHigh : ∀ k < R.nodes, ∀ p, (∑ z, high k p z) ≤ (2/3 : ℝ)^(3^v) *
      R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial (cvqcPrivate8_chart R B hJobs hRoster fresh hFresh) blank k p) :
    (∑ z, ∑ k ∈ Finset.range R.nodes, ∑ p, high k p z) ≤
      (R.nodes : ℝ)*(2/3 : ℝ)^(3^v) *
        R.originalCCZForestVisibleBudget P (cvqcPrivate8_chart R B hJobs hRoster fresh hFresh) 0 initial blank := by
  let budget := R.originalCCZForestHighPrefixBudget split tracks start gates reports cap leaf initial (cvqcPrivate8_chart R B hJobs hRoster fresh hFresh) blank
  have hBound := originalCCZDependentAcceptedHigh_le R.nodes (3^v) budget high
    (R.originalCCZForestHighPrefixBudget_step split tracks start gates reports cap leaf initial blank
      B hJobs hRoster fresh hFresh hRetired hBlank) hHigh
  simpa only [budget,originalCCZForestHighPrefixBudget,zero_le,eq_self,or_true,true_or,true_and,if_true,pow_zero,one_mul,
    originalCCZForestVisibleState] using hBound

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideOrder


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 13000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate9_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate9_Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate9_Roots R → CCZPublicMembers depth)
variable (j : cvqcPrivate9_Roots R) (node : CCZTreeNode depth)
private abbrev cvqcPrivate9_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate9_Pads := R.originalCCZForestSlots lam C (cvqcPrivate9_rank R j node) member → Pad (Positions v)

/-- The current physical preparation job cannot occur among any of the
passive groups, even when the alternative member itself stays unopened. -/
theorem outside_aux_ne_current
    (i : cvqcPrivate9_Roots R) (n : CCZTreeNode depth)
    (hOutside : ∀ p : CCZNodeAuxPacket,
      (.inl (i,.inr (n,p)) : R.OriginalCCZForestSlot lam C) ∈ R.OriginalCCZForestOutside member j node) :
    (i,n) ≠ (j,node) := by
  intro h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  let p : CCZNodeAuxPacket := .gadget 0 0 ((false,0),0)
  exact (hOutside p).2 ⟨.inr (n,p),Or.inl ⟨p,rfl⟩,rfl⟩

/-- A different original node cannot use the current node's control
order address for any of its auxiliary preparations. -/
theorem auxOrderAddress_ne_control {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (i j : cvqcPrivate9_Roots S) (n m : CCZTreeNode (TargetOriginalTreeDepth lam C)) (a : CCZPreparedAuxJob)
    (hDiff : (i,n) ≠ (j,m)) (c : Fin 14) (g : Fin 3) :
    (auxJob (before := (S.rootAt i).before) (after := (S.rootAt i).after) n a).val ≠
      cczUseControlJob (firstNodeJob (S.rootAt j).before m) c g := by
  let E := targetOriginalCCZRootEquiv S hJobs
  obtain ⟨x,rfl⟩ := E.surjective i
  obtain ⟨y,rfl⟩ := E.surjective j
  let p := a.nodePacket a.first
  let q : CCZNodeAuxPacket := .gadget c g ((false,0),0)
  let A := targetOriginalInternalCCZJob S hJobs x n p
  let B := targetOriginalInternalCCZJob S hJobs y m q
  have hA : (auxJob (before := (S.rootAt (E x)).before) (after := (S.rootAt (E x)).after) n a).val = A.val := by
    change _ = (cczGlobalAuxJob (S.rootAt (E x)).before (S.rootAt (E x)).after n (cczPreparedAuxPacketEquiv p)).val
    rw [show p = a.nodePacket a.first from rfl,a.nodePacket_chart,auxJob_packet]
  have hB : cczUseControlJob (firstNodeJob (S.rootAt (E y)).before m) c g = B.val := by
    change _ = (cczGlobalAuxJob (S.rootAt (E y)).before (S.rootAt (E y)).after m (cczPreparedAuxPacketEquiv q)).val
    rw [cczGlobalAuxJob_val]
    change cczUseControlJob (firstNodeJob (S.rootAt (E y)).before m) c g =
      firstNodeJob (S.rootAt (E y)).before m + (229 + (finProdFinEquiv (c,g) : Fin 42).val)
    unfold cczUseControlJob
    omega
  intro h
  have he : A.val = B.val := hA.symm.trans (h.trans hB)
  have hRoot : x = y := targetCCZRosterInterval_unique x y _
    (targetOriginalInternalCCZJob_interval S hJobs x n p).2
    (he.symm ▸ (targetOriginalInternalCCZJob_interval S hJobs y m q).2)
  subst y
  have hNode := (cczGlobalAuxJob_same (S.rootAt (E x)).before (S.rootAt (E x)).after n m
    (cczPreparedAuxPacketEquiv p) (cczPreparedAuxPacketEquiv q) he).1
  exact hDiff (Prod.ext rfl hNode)

/-- The current order mean preserves each decoded outside auxiliary
preparation bit at its original absolute roster address. -/
theorem originalCCZForestDecodedOrderWindow_eq_outside_aux {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < S.nodes) (p : Fin k → Fin 14 → Fin 3 → Bool)
    (o o' : Fin 14 → Fin 3 → Bool) (f : Fin (S.nodes-(k+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : cvqcPrivate9_Roots S) (n : CCZTreeNode (TargetOriginalTreeDepth lam C)) (a : CCZPreparedAuxJob) :
    let address := S.literalForestNodeEquiv.symm ⟨k,hk⟩
    let m := auxJob (before := (S.rootAt i).before) (after := (S.rootAt i).after) n a
    let j := Fin.cast (congrArg List.length ((S.rootAt i).jobsEq.symm.trans hJobs)) m
    let M := originalForestTargetDecodedOrderFields lam C
    let F (u : Fin 14 → Fin 3 → Bool) :=
      (S.originalCCZForestChronologicalOrders hJobs).symm ((NativeCCZRun.originalCCZForestOrderWindow hk).symm (p,u,f))
    (i,n) ≠ address → M.symm (F o,target,other) j = M.symm (F o',target,other) j := by
  intro address m j M F hOutside
  exact S.originalCCZForestDecodedOrderWindow_eq_off_current hJobs k hk p o o' f target other j
    (auxOrderAddress_ne_control S hJobs i address.1 n address.2 a hOutside)

/-- The exact decoded preparation order word obtained by replacing
the current original node's order and holding all other fields fixed. -/
def originalCCZForestDecodedOrderWord {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (k : ℕ) (hk : k < S.nodes) (p : Fin k → Fin 14 → Fin 3 → Bool)
    (o : Fin 14 → Fin 3 → Bool) (f : Fin (S.nodes-(k+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool) : List Bool :=
  List.ofFn ((originalForestTargetDecodedOrderFields lam C).symm
    ((S.originalCCZForestChronologicalOrders hJobs).symm ((NativeCCZRun.originalCCZForestOrderWindow hk).symm (p,o,f)),target,other))

theorem originalCCZForestDecodedOrderWord_current {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C)
    (j : cvqcPrivate9_Roots S) (node : CCZTreeNode (TargetOriginalTreeDepth lam C))
    (p : Fin (S.literalForestNodeEquiv (j,node)).val → Fin 14 → Fin 3 → Bool)
    (o : Fin 14 → Fin 3 → Bool)
    (f : Fin (S.nodes-((S.literalForestNodeEquiv (j,node)).val+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : Fin 14) (g : Fin 3) :
    let h := S.literalForestNodeEquiv (j,node)
    (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o f target other).getD
      (cczUseControlJob (firstNodeJob (S.rootAt j).before node) i g) false = o i g := by
  intro h
  have he : S.literalForestNodeEquiv.symm ⟨h.val,h.isLt⟩ = (j,node) := S.literalForestNodeEquiv.symm_apply_apply _
  have ho := S.originalCCZForestDecodedOrderWindow_current hJobs h.val h.isLt p o f target other i g
  let address := S.literalForestNodeEquiv.symm ⟨h.val,h.isLt⟩
  change (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o f target other).getD
    (cczUseControlJob (firstNodeJob (S.rootAt address.1).before address.2) i g) false = o i g at ho
  rw [show address = (j,node) from he] at ho
  exact ho

theorem originalCCZForestDecodedOrderWord_aux {ambient lam : ℕ} {C : TargetCircuit}
    (S : NativeCCZRun (TargetOriginalCodeLevel lam C) (TargetOriginalTreeDepth lam C) ambient)
    (hJobs : S.jobs = protocolPreparationJobs lam C) (j : cvqcPrivate9_Roots S) (node : CCZTreeNode (TargetOriginalTreeDepth lam C))
    (p : Fin (S.literalForestNodeEquiv (j,node)).val → Fin 14 → Fin 3 → Bool)
    (o o' : Fin 14 → Fin 3 → Bool)
    (f : Fin (S.nodes-((S.literalForestNodeEquiv (j,node)).val+1)) → Fin 14 → Fin 3 → Bool)
    (target : TargetCCZIndex lam C × Fin 3 → Bool) (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
    (i : cvqcPrivate9_Roots S) (n : CCZTreeNode (TargetOriginalTreeDepth lam C)) (a : CCZPreparedAuxJob) (hDiff : (i,n) ≠ (j,node)) :
    let h := S.literalForestNodeEquiv (j,node)
    let t := auxJob (before := (S.rootAt i).before) (after := (S.rootAt i).after) n a
    (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o f target other).getD t.val false =
      (originalCCZForestDecodedOrderWord S hJobs h.val h.isLt p o' f target other).getD t.val false := by
  intro h t
  have he : S.literalForestNodeEquiv.symm ⟨h.val,h.isLt⟩ = (j,node) := S.literalForestNodeEquiv.symm_apply_apply _
  have ht : t.val < (protocolPreparationJobs lam C).length := t.isLt.trans_eq (congrArg List.length ((S.rootAt i).jobsEq.symm.trans hJobs))
  have hAux := originalCCZForestDecodedOrderWindow_eq_outside_aux S hJobs h.val h.isLt p o o' f target other i n a (he.symm ▸ hDiff)
  unfold originalCCZForestDecodedOrderWord
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ht),
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact ht),List.getElem_ofFn,List.getElem_ofFn]
  exact hAux

/-- The actual prepared auxiliary order reads its own absolute roster
bit, also at an address that was never opened by the current node. -/
theorem replayBlock_auxOrder_eq_getD
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate9_rank R j node) V x start gates reports split tracks lam C)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (p : cvqcPrivate9_Pads (C := C) (lam := lam) R member j node) (i : cvqcPrivate9_Roots R) (n : CCZTreeNode depth) (a : CCZPreparedAuxJob) :
    (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).auxOriginalOrder gates reports
      (L.witness p).layout.keyDigits hSlots n a =
    (FourRosterReplay.secrets (L.witness p).layout.tapes).getD
      (auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n a).val false := by
  let B := (L.witness p).layout
  let A := R.originalCCZReplayBlock B L.originalJobs i
  let t := auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n a
  have hFit : t.val < (FourRosterReplay.secrets B.tapes).length := by
    rw [FourRosterReplay.secrets,List.length_map,← B.tapesLength,← L.originalJobs,(R.rootAt i).jobsEq]
    exact t.isLt
  change A.auxOriginalOrder gates reports B.keyDigits hSlots n a = (FourRosterReplay.secrets B.tapes).getD t.val false
  rw [List.getD_eq_getElem _ _ hFit]
  rfl

/-- The exact passive physical column depends only on the surviving
auxiliary preparation orders and the fixed target orders. -/
def OriginalCCZOutsideOrderSpec
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate9_rank R j node) V x start gates reports split tracks lam C)
    (M : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate9_rank R j node) V x start gates reports split tracks lam C)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (seed : cvqcPrivate9_Pads (C := C) (lam := lam) R member j node)
    (clear : cvqcPrivate9_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate9_Fresh v lam ambient C)
    (retired : cvqcPrivate9_Roots R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate9_Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient) : Prop :=
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C (cvqcPrivate9_rank R j node) member)
  let ξ := R.originalCCZForestExterior all retired blank
  (∀ p i, (R.originalCCZReplayBlock (L.witness p).layout L.originalJobs i).place = (R.rootAt i).layout.place) →
  (∀ p i, (R.originalCCZReplayBlock (M.witness p).layout M.originalJobs i).place = (R.rootAt i).layout.place) →
  R.OriginalCCZForestClearInvariant leaf (cvqcPrivate9_rank R j node) clear →
  (∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π) →
  (∀ p, (M.witness p).layout.perm = flatTrapPermutation R.π) →
  (∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes) →
  (∀ p, FourRosterReplay.secrets (M.witness p).layout.tapes = FourRosterReplay.secrets (M.witness seed).layout.tapes) →
  (∀ (i : cvqcPrivate9_Roots R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u)) →
  (∀ a u, place (.inr a,u) = fresh (a,u)) →
  (∀ z : Qubits ambient, ξ (ambientPacketBasis all z).2 = (∏ i : cvqcPrivate9_Roots R, retired i z) * blank z) →
  (∀ (i : cvqcPrivate9_Roots R) n (a : CCZPreparedAuxJob), (i,n) ≠ (j,node) →
    let t := auxJob (before := (R.rootAt i).before) (after := (R.rootAt i).after) n a
    (FourRosterReplay.secrets (L.witness seed).layout.tapes).getD t.val false =
      (FourRosterReplay.secrets (M.witness seed).layout.tapes).getD t.val false) →
  ∀ a : J → Pad (Positions v),
    pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a =
      pureNodeOutside R member j node M seed hSlots clear order fresh retired blank a

/-- Holding the surviving original order addresses fixed leaves the
actual passive column unchanged throughout the current order average. -/
theorem pureNodeOutside_eq_of_outsideOrders
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate9_rank R j node) V x start gates reports split tracks lam C)
    (M : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate9_rank R j node) V x start gates reports split tracks lam C)
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (seed : cvqcPrivate9_Pads (C := C) (lam := lam) R member j node)
    (clear : cvqcPrivate9_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate9_Fresh v lam ambient C)
    (retired : cvqcPrivate9_Roots R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate9_Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient) :
    OriginalCCZOutsideOrderSpec R member j node L M hSlots seed clear order fresh retired blank leaf place := by
  delta OriginalCCZOutsideOrderSpec
  intro J all ξ hL hM hClear hCodeL hCodeM hTapeL hTapeM hPlace hFresh hξ hAux a
  have hLeft := (pureNodeOutside_uniform_of_recorded R member j node L seed hSlots hL
    (replayBlock_recordedAux_of_jobs L hSlots) clear order fresh retired blank
    leaf hClear hCodeL hTapeL place hPlace hFresh hξ).2
  have hRight := (pureNodeOutside_uniform_of_recorded R member j node M seed hSlots hM
    (replayBlock_recordedAux_of_jobs M hSlots) clear order fresh retired blank
    leaf hClear hCodeM hTapeM place hPlace hFresh hξ).2
  let φL := R.originalCCZForestPreparedOutsideGroup (L.witness seed).layout L.originalJobs member j node gates reports hSlots clear order
  let φM := R.originalCCZForestPreparedOutsideGroup (M.witness seed).layout M.originalJobs member j node gates reports hSlots clear order
  have hGroups : φL = φM := by
    funext g
    rcases g with (⟨i,c⟩|⟨i,n,z⟩)|c
    · rfl
    · apply congrArg (fun b => originalAuxRootBareColumn v b z)
      exact (replayBlock_auxOrder_eq_getD R member j node L hSlots seed i n.1 z).trans
        ((hAux i n.1 z (outside_aux_ne_current R (C := C) (lam := lam) member j node i n.1 n.2.2)).trans
          (replayBlock_auxOrder_eq_getD R member j node M hSlots seed i n.1 z).symm)
    · rfl
  funext x
  rw [hLeft a x, hRight a x]
  change (packetBankPadMatrix R.π _ *ᵥ R.originalCCZForestOutsideClearProduct member j node φL) _ * _ =
    (packetBankPadMatrix R.π _ *ᵥ R.originalCCZForestOutsideClearProduct member j node φM) _ * _
  rw [hGroups]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestStartGeometry


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

private abbrev cvqcPrivate10_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate10_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate10_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {Vfy : ClassicalVerifier} {x : Str} {ambient lam start gates reports : ℕ} {C : TargetCircuit}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (A B : OriginalCCZBoundaryRealization (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) ambient lam C Vfy x start gates reports 0 split tracks)

/-- The literal CCZ runtime has taken no steps at an admitted boundary
with the original zero ledger index. -/
theorem initialSeed : A.seed = NativeCCZKeyState.initial ambient A.run.nodes := by
  have hLength : A.prior.length = start := by simpa using A.length
  have h : A.run.stateAt split tracks start (Vfy.msgBound x) A.prior =
      some (NativeCCZKeyState.initial ambient A.run.nodes) := by
    unfold NativeCCZRun.stateAt
    rw [hLength,Nat.sub_self,Nat.zero_min]
    rfl
  exact Option.some.inj (A.state.symm.trans h)

/-- The unopened target wires are fixed by the common physical roster
already at the original zero CCZ boundary. -/
theorem startFreshPlacement_eq (hDepth : 0 < cvqcPrivate10_D lam C) (hPlace : A.layout.place = B.layout.place)
    (hGeometry : A.run.SuffixGeometryOn B.run 0) :
    targetOriginalFreshPacketPlacement A.layout A.run A.jobs A.roster hDepth A.seed =
      targetOriginalFreshPacketPlacement B.layout B.run B.jobs B.roster hDepth B.seed := by
  have hNodes : A.run.nodes = B.run.nodes := by
    unfold NativeCCZRun.nodes
    rw [hGeometry.jobs]
  have hState : A.seed = B.seed := A.initialSeed.trans
    ((congrArg (NativeCCZKeyState.initial ambient) hNodes).trans B.initialSeed.symm)
  have hChart := A.layout.selectedPhysicalInput_eq_of_place B.layout A.run B.run A.jobs B.jobs hDepth A.seed B.seed
    hPlace A.roster B.roster (fun _ => congrArg (cczStateMembers _ ∘ NativeCCZKeyState.verifierState) hState)
  apply Function.Embedding.ext
  intro z
  exact congrArg (fun chart : TargetSelectedPhysicalInput (cvqcPrivate10_V lam C) lam C ambient => chart.originalFreshWire z) hChart

/-- Equal physical selected rosters give the same untranslated blank
outside amplitude at the original forest entry. -/
theorem startBlank_eq (hDepth : 0 < cvqcPrivate10_D lam C) (hPlace : A.layout.place = B.layout.place)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate10_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate10_V lam C) ≤ reports) :
    let geomA := A.run.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
    let geomB := B.run.targetOriginalCCZForestPlace B.layout B.jobs B.roster hDepth B.seed
    let p := A.run.originalCCZForestPlaceOn geomA (A.run.originalCCZForestSlots lam C 0 A.member)
    let q := B.run.originalCCZForestPlaceOn geomB (B.run.originalCCZForestSlots lam C 0 B.member)
    (fun z : Qubits ambient => (if (ambientPacketBasis p z).2 = (fun _ => false) then 1 else 0 : ℂ)) =
      fun z : Qubits ambient => if (ambientPacketBasis q z).2 = (fun _ => false) then 1 else 0 := by
  intro geomA geomB p q
  have hRange : Set.range p = Set.range q := by
    have hLeft := A.run.targetOriginalCCZForestStart_range A.jobs A.member A.layout A.roster hDepth A.seed slots
    have hRight := B.run.targetOriginalCCZForestStart_range B.jobs B.member B.layout B.roster hDepth B.seed slots
    change Set.range p = forestSelectedWires A.layout.place isPreparedLeaf at hLeft
    change Set.range q = forestSelectedWires B.layout.place isPreparedLeaf at hRight
    exact hLeft.trans ((congrArg (fun z => forestSelectedWires z isPreparedLeaf) hPlace).trans hRight.symm)
  funext z
  have hZero : (ambientPacketBasis p z).2 = (fun _ => false) ↔ (ambientPacketBasis q z).2 = (fun _ => false) := by
    constructor
    · intro h
      funext j
      rw [ambientPacketBasis_unused]
      exact congrFun h ⟨j.val,by rw [hRange]; exact j.property⟩
    · intro h
      funext j
      rw [ambientPacketBasis_unused]
      exact congrFun h ⟨j.val,by rw [← hRange]; exact j.property⟩
  by_cases hz : (ambientPacketBasis p z).2 = (fun _ => false)
  · rw [if_pos hz,if_pos (hZero.mp hz)]
  · rw [if_neg hz,if_neg (fun h => hz (hZero.mpr h))]

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZBoundaryRealization

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighBudget


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate11_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate11_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate11_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate11_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate11_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate11_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate11_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate11_Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (fresh : cvqcPrivate11_Fresh v lam ambient C)
variable (hFresh : ∀ i : cvqcPrivate11_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (j : cvqcPrivate11_Roots R) (node : CCZTreeNode depth)
variable (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient) (pick : cvqcPrivate11_Pick)
private abbrev cvqcPrivate11_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate11_clock := start+cvqcPrivate11_rank R j node*cvqcPrivate11_Rounds

/-- The literal next-boundary trace charge for one original raw reply
and its Pauli records, before the private order and code average. -/
def originalCCZForestLiteralHighCharge
    (raw : Path P (cvqcPrivate11_clock R start j node) cvqcPrivate11_Rounds) (q : cvqcPrivate11_Mask v) (s : cvqcPrivate11_Syn v × cvqcPrivate11_Syn v) (d : OriginalDecoderPauliTape v) : ℝ :=
  let k := cvqcPrivate11_rank R j node
  let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
  let members := currentMember R state.member j node pick
  let Q := (R.rootAt j).layout
  let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
  let advance := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let ξ := R.originalCCZForestExterior all state.retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks (cvqcPrivate11_clock R start j node) gates reports cap
  let fields := NativePacketPathFields.adaptive P cmd (cvqcPrivate11_clock R start j node) cvqcPrivate11_Rounds raw state.prior
  ∑ i : cvqcPrivate11_Inactive v, ∑ l : SyndromeRetiredBank v,
    Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap fields q s d all advance ξ state.operator i l

/-- Integrate all genuine literal raw and Pauli labels at a fixed original
disclosure. The conditional clear weights can depend on the code. The
pointwise input already averages the current private order. -/
def OriginalCCZForestLiteralFirstHighSpec (bad : Fin 14) (H : cvqcPrivate11_Code v → Type*) [∀ π, Fintype (H π)]
    (weight : (π : cvqcPrivate11_Code v) → H π → ℝ)
    (mass : Path P (cvqcPrivate11_clock R start j node) cvqcPrivate11_Rounds → cvqcPrivate11_Mask v → cvqcPrivate11_Syn v × cvqcPrivate11_Syn v → OriginalDecoderPauliTape v →
      (π : cvqcPrivate11_Code v) → H π → ℝ) : Prop :=
  let k := cvqcPrivate11_rank R j node
  let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
  let members := currentMember R state.member j node pick
  let Q := (R.rootAt j).layout
  let all := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C k members)
  let advance := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C (k+1) members)
  let ξ := R.originalCCZForestExterior all state.retired blank
  let cmd := Q.originalCCZSelectedNodeNext node (members j) split tracks (cvqcPrivate11_clock R start j node) gates reports cap
  let fields raw := NativePacketPathFields.adaptive P cmd (cvqcPrivate11_clock R start j node) cvqcPrivate11_Rounds raw state.prior
  (∀ π h, 0 ≤ weight π h) → (∀ π, (∑ h, weight π h) ≤ 1) →
  (∀ raw q s d π h, P.steps.length < cvqcPrivate11_clock R start j node+154 → mass raw q s d π h = 0) →
  (∀ raw q s d π h, mass raw q s d π h ≤ if originalNodeHighUnchecked v split bad q s d π then
    (Fintype.card cvqcPrivate11_Pick : ℝ)⁻¹ * ∑ i : cvqcPrivate11_Inactive v, ∑ l : SyndromeRetiredBank v,
      Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap (fields raw) q s d all advance ξ state.operator i l
    else 0) →
  (Fintype.card (cvqcPrivate11_Code v) : ℝ)⁻¹ * (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass raw q s d π h) ≤
    (Fintype.card cvqcPrivate11_Pick : ℝ)⁻¹ * ((2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P geom k state blank)

/-- The averaged positive first-high contribution at a disclosed original
member has its exact control-order cost and one trap-check factor. -/
theorem originalCCZForestLiteralFirstHigh_le (bad : Fin 14) (H : cvqcPrivate11_Code v → Type*) [∀ π, Fintype (H π)]
    (weight : (π : cvqcPrivate11_Code v) → H π → ℝ)
    (mass : Path P (cvqcPrivate11_clock R start j node) cvqcPrivate11_Rounds → cvqcPrivate11_Mask v → cvqcPrivate11_Syn v × cvqcPrivate11_Syn v → OriginalDecoderPauliTape v →
      (π : cvqcPrivate11_Code v) → H π → ℝ) :
    R.OriginalCCZForestLiteralFirstHighSpec B hJobs hRoster fresh hFresh split tracks start gates reports cap j node state blank pick
      bad H weight mass := by
  delta OriginalCCZForestLiteralFirstHighSpec
  intro k geom members Q all advance ξ cmd fields hWeight hSum hEmpty hMass
  let scale := (Fintype.card cvqcPrivate11_Pick : ℝ)
  have hScale : 0 < scale := by dsimp [scale]; positivity
  let mass' raw q s d π h := scale * mass raw q s d π h
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) members j node
  let outside := R.originalCCZForestPlaceOn geom J
  let replay := R.originalCCZReplayBlock B hJobs j
  have chart : replay.place = Q.place := replay.place_eq_of_roster Q
    ((B.originalCCZBlock_roster (hJobs.symm.trans (R.rootAt j).jobsEq)).trans (hRoster.trans (R.rootAt j).rosterEq.symm))
  have hb : replay.fullBankPlace node (members j) = Q.fullBankPlace node (members j) := by
    unfold fullBankPlace
    rw [chart]
  have ha : replay.originalNodeDecoderActivePlace node (members j) = Q.originalNodeDecoderActivePlace node (members j) := by
    unfold originalNodeDecoderActivePlace
    rw [chart]
  have ⟨hApart,hAll⟩ := R.originalCCZForestPlaceOn_cut B hJobs hRoster fresh hFresh members j node
  have ⟨hNext,hRetired⟩ := R.originalCCZForestPlaceOn_next B hJobs hRoster fresh hFresh members j node
  change Disjoint (Set.range (replay.fullBankPlace node (members j))) (Set.range outside) at hApart
  change Set.range all = Set.range (replay.fullBankPlace node (members j)) ∪ Set.range outside at hAll
  change Set.range advance = Set.range (replay.originalNodeDecoderActivePlace node (members j)) ∪ Set.range outside at hNext
  change ∀ z ∈ node.retiredNodePackets (members j), ∀ u, replay.place (z,u) ∉ Set.range advance at hRetired
  rw [hb] at hApart hAll
  rw [ha] at hNext
  rw [chart] at hRetired
  have hm (raw : Path P (cvqcPrivate11_clock R start j node) cvqcPrivate11_Rounds) q s d π h :
      mass' raw q s d π h ≤ if originalNodeHighUnchecked v split bad q s d π then
        ∑ i : cvqcPrivate11_Inactive v, ∑ l : SyndromeRetiredBank v,
          Q.originalNodeLiteralPlacedCharge node (members j) split tracks cap (fields raw) q s d all advance ξ state.operator i l
        else 0 := by
    have h := mul_le_mul_of_nonneg_left (hMass raw q s d π h) hScale.le
    by_cases hh : originalNodeHighUnchecked v split bad q s d π
    · simpa only [mass',scale,if_pos hh,← mul_assoc,mul_inv_cancel₀ hScale.ne',one_mul] using h
    · simpa only [mass',if_neg hh,mul_zero] using h
  have hBound := Q.originalNodeLiteralFirstHighBudget_le node (members j) split tracks P cmd
    (cvqcPrivate11_clock R start j node) cap state.prior all outside advance hApart hAll hNext hRetired ξ state.operator bad H
    weight mass' hWeight hSum (fun raw q s d π h hn => by simp only [mass',hEmpty raw q s d π h hn,mul_zero]) hm
  have hReference : refMass (R.originalCCZForestReference all state.retired blank) state.operator =
      R.originalCCZForestVisibleBudget P geom k state blank := by
    have hSlots := R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C) k state.member members
      (currentMember_past R state.member j node pick)
    unfold originalCCZForestVisibleBudget
    exact congrArg (fun S => refMass (R.originalCCZForestReference (R.originalCCZForestPlaceOn geom S) state.retired blank)
      state.operator) hSlots.symm
  have hBound' : (Fintype.card (cvqcPrivate11_Code v) : ℝ)⁻¹ * (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass' raw q s d π h) ≤
      (2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P geom k state blank := by
    exact hBound.trans_eq (congrArg ((2/3 : ℝ)^(3^v) * ·) hReference)
  have h := mul_le_mul_of_nonneg_left hBound' (inv_nonneg.mpr hScale.le)
  have hFactor : (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass' raw q s d π h) =
      scale * (∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass raw q s d π h) := by
    simp only [mass',Finset.mul_sum,mul_left_comm]
  rw [hFactor,mul_left_comm ((Fintype.card (cvqcPrivate11_Code v) : ℝ)⁻¹) scale,
    ← mul_assoc,inv_mul_cancel₀ hScale.ne',one_mul] at h
  exact h

/-- The disclosed original members collectively cost one reference
budget. Each disclosed member already carries the matching private
current-order rate. -/
theorem originalCCZForestLiteralFirstHigh_allMembers_le (bad : Fin 14) (H : cvqcPrivate11_Code v → Type*) [∀ π, Fintype (H π)]
    (weight : (π : cvqcPrivate11_Code v) → H π → ℝ)
    (mass : cvqcPrivate11_Pick → Path P (cvqcPrivate11_clock R start j node) cvqcPrivate11_Rounds → cvqcPrivate11_Mask v → cvqcPrivate11_Syn v × cvqcPrivate11_Syn v → OriginalDecoderPauliTape v →
      (π : cvqcPrivate11_Code v) → H π → ℝ)
    (hWeight : ∀ π h, 0 ≤ weight π h) (hSum : ∀ π, (∑ h, weight π h) ≤ 1)
    (hEmpty : ∀ m raw q s d π h, P.steps.length < cvqcPrivate11_clock R start j node+154 → mass m raw q s d π h = 0)
    (hMass : ∀ m raw q s d π h, mass m raw q s d π h ≤ if originalNodeHighUnchecked v split bad q s d π then
      (Fintype.card cvqcPrivate11_Pick : ℝ)⁻¹ * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
        split tracks start gates reports cap j node state blank m raw q s d
      else 0) :
    (Fintype.card (cvqcPrivate11_Code v) : ℝ)⁻¹ * (∑ m : cvqcPrivate11_Pick, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π, ∑ h, weight π h * mass m raw q s d π h) ≤
      (2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P (R.originalCCZForestPlace B hJobs hRoster fresh hFresh)
        (cvqcPrivate11_rank R j node) state blank := by
  let value := (2/3 : ℝ)^(3^v) * R.originalCCZForestVisibleBudget P (R.originalCCZForestPlace B hJobs hRoster fresh hFresh)
    (cvqcPrivate11_rank R j node) state blank
  have hMember (m : cvqcPrivate11_Pick) := R.originalCCZForestLiteralFirstHigh_le B hJobs hRoster fresh hFresh
    split tracks start gates reports cap j node state blank m bad H weight (mass m) hWeight hSum (hEmpty m) (hMass m)
  have hCard : (Fintype.card cvqcPrivate11_Pick : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ ∑ _ : cvqcPrivate11_Pick, (Fintype.card cvqcPrivate11_Pick : ℝ)⁻¹ * value := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ => hMember m
    _ = value := by
      simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← mul_assoc,mul_inv_cancel₀ hCard,one_mul]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighCellAverage


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate12_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate12_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate12_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate12_Order := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate12_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate12_Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun v depth ambient) (member : cvqcPrivate12_Roots R → CCZPublicMembers depth)
variable (j : cvqcPrivate12_Roots R) (node : CCZTreeNode depth)
private abbrev cvqcPrivate12_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate12_Pads (k : ℕ) := R.originalCCZForestSlots lam C k member → Pad (Positions v)

private theorem cvqcPrivate12_average_re_sum {A O : Type*} [Fintype A] [Fintype O] (f : A → O → ℂ) :
    (∑ z : O, (((Fintype.card A : ℂ)⁻¹ • ∑ a : A, f a) z).re) =
      (Fintype.card A : ℝ)⁻¹ * ∑ a : A, ∑ z : O, (f a z).re := by
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.re_ofReal_mul,Complex.re_sum,← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- At one fixed disclosed member the actual reader can vary with its
entire private order word. Its uniform current order average draws
from exactly one original unchecked support charge. -/
def OriginalCCZForestHighCellAverageSpec {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate12_rank R j node) V x start gates reports split tracks lam C)
    (seed : cvqcPrivate12_Pads (C := C) (lam := lam) R member (cvqcPrivate12_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate12_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate12_Fresh v lam ambient C)
    (retired : cvqcPrivate12_Roots R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate12_Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (F : NativePacketPathFields P.n) (q : cvqcPrivate12_Mask v) (s : cvqcPrivate12_Syn v × cvqcPrivate12_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Fin 14)
    (read : cvqcPrivate12_Order → cvqcPrivate12_Pads (C := C) (lam := lam) R member (cvqcPrivate12_rank R j node+1) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (actual : cvqcPrivate12_Order → O → ℂ) : Prop :=
  let k := cvqcPrivate12_rank R j node
  let cap := V.msgBound x
  let J := R.OriginalCCZForestOutside (lam := lam) (C := C) member j node
  let all := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C k member)
  let outside := R.originalCCZForestPlaceOn place J
  let advance := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C (k+1) member)
  let ξ := R.originalCCZForestExterior all retired blank
  let p := Q.fullBankPlace node (member j)
  let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
  let out := pureNodeOutside R member j node L seed hSlots clear order fresh retired blank
  let ψ (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
  let T := cvqcPrivate12_Pads (C := C) (lam := lam) R member (k+1)
  letI : Fintype T := Fintype.ofFinite _
  L.HasGeometry → R.OriginalCCZForestClearInvariant leaf k clear →
  (∀ p, (L.witness p).layout.perm = flatTrapPermutation R.π) →
  (∀ p, FourRosterReplay.secrets (L.witness p).layout.tapes = FourRosterReplay.secrets (L.witness seed).layout.tapes) →
  (∀ (i : cvqcPrivate12_Roots R) a u, place (.inl (i,a),u) = (R.rootAt i).layout.place (a,u)) →
  (∀ a u, place (.inr a,u) = fresh (a,u)) →
  (∀ z : Qubits ambient, ξ (ambientPacketBasis all z).2 = (∏ i : cvqcPrivate12_Roots R, retired i z) * blank z) →
  (∀ a, SupportedAwayFrom (Set.range p) (out a)) →
  Disjoint (Set.range p) (Set.range outside) →
  Set.range all = Set.range p ∪ Set.range outside →
  Set.range advance = Set.range (Q.originalNodeDecoderActivePlace node (member j)) ∪ Set.range outside →
  (∀ z ∈ node.retiredNodePackets (member j), ∀ u, Q.place (z,u) ∉ Set.range advance) →
  R.originalCCZNodeBadIndex leaf j node = some bad →
  (∀ o p (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ), ρ.PosSemidef → (∑ u, (read o p ρ u).re) ≤ ρ.trace.re) →
  (∀ o, actual o = if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad) then
    (Fintype.card T : ℂ)⁻¹ • ∑ t : T,
      Q.originalNodePauliReadout node (member j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
        (fun b => ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i))
    else 0) →
  (Fintype.card cvqcPrivate12_Order : ℝ)⁻¹ * ∑ o, ∑ z, (actual o z).re ≤
    if originalNodeHighUnchecked v split bad q s d R.π then
      (Fintype.card cvqcPrivate12_Order : ℝ)⁻¹ * ∑ i : cvqcPrivate12_Inactive v, ∑ l : SyndromeRetiredBank v,
        Q.originalNodeLiteralPlacedCharge node (member j) split tracks cap F q s d all advance ξ G i l
    else 0

/-- The exact selected high readers, summed across the independent
current orders, give the pointwise input of the original high budget. -/
theorem originalCCZForestHighCellAverage_le {before after : List PreparationTreeKind} {O : Type*} [Fintype O]
    (Q : CCZGlobalPreparationLayout v depth ambient before after)
    [Fintype (Q.OriginalNodeLoadedReference node (member j))] [DecidableEq (Q.OriginalNodeLoadedReference node (member j))]
    (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate12_rank R j node) V x start gates reports split tracks lam C)
    (seed : cvqcPrivate12_Pads (C := C) (lam := lam) R member (cvqcPrivate12_rank R j node))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate12_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate12_Fresh v lam ambient C)
    (retired : cvqcPrivate12_Roots R → QState ambient) (blank : QState ambient)
    (leaf : cvqcPrivate12_Roots R → Fin (14^depth) → Bool)
    (place : R.OriginalCCZForestSlot lam C × Fin (3*7^v) ↪ Fin ambient)
    (F : NativePacketPathFields P.n) (q : cvqcPrivate12_Mask v) (s : cvqcPrivate12_Syn v × cvqcPrivate12_Syn v) (d : OriginalDecoderPauliTape v)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (bad : Fin 14)
    (aux : UseAuxiliaryPads (Pad (Positions v))) (opened : OriginalNodeOpenedKeys v) (nodeOrder : cvqcPrivate12_Order)
    (read : cvqcPrivate12_Order → cvqcPrivate12_Pads (C := C) (lam := lam) R member (cvqcPrivate12_rank R j node+1) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (actual : cvqcPrivate12_Order → O → ℂ) :
    OriginalCCZForestHighCellAverageSpec R member j node Q L seed hSlots clear order fresh retired blank leaf place F q s d G bad read actual := by
  delta OriginalCCZForestHighCellAverageSpec
  intro k cap J all outside advance ξ p D out ψ T
  letI : Fintype T := Fintype.ofFinite _
  intro hGeom hClear hCode hTape hPlace hFresh hξ hOut hApart hAll hNext hRet hBad hRead hActual
  by_cases hHigh : NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧ ¬originalCCZNodeLow v split q s d (some bad)
  · obtain ⟨b,hb,first,hFirst⟩ := originalCCZNodeFirstHigh_of_not_low split q s d (some bad) hHigh.2
    have hb' : bad = b := Option.some.inj hb
    subst b
    let support := oneBadReadSupport v split bad (nativeUseLayerTapeTable v q) ((nativeOriginalSyndromeMaskEquiv v).symm s)
      (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)) first
    have hGuard : originalNodeHighUnchecked v split bad q s d R.π ↔
        support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) first).unchecked := by
      constructor
      · rintro ⟨f,hf,hs⟩
        have hf' := Option.some.inj (hf.symm.trans hFirst)
        subst f
        exact hs
      · intro hs
        exact ⟨first,hFirst,hs⟩
    have hBound := originalSelectedHighCell_orderMean_le R member j node Q L hGeom seed hSlots clear order fresh retired blank
      leaf hClear hCode hTape place hPlace hFresh F q s d G bad hBad aux opened nodeOrder first hFirst hHigh.1.2
      read hRead hξ hOut hApart hAll hNext hRet
    have hRow (o : cvqcPrivate12_Order) : (∑ z, (actual o z).re) = (Fintype.card T : ℝ)⁻¹ * ∑ t : T, ∑ z,
        (Q.originalNodePauliReadout node (member j) split tracks R.π cap F q s d G (D t).1 ψ (out (D t).2) (read o t)
          (fun b => ∀ i, member j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)) z).re := by
      rw [hActual o,if_pos hHigh]
      exact cvqcPrivate12_average_re_sum _
    simp only [hRow,← Finset.mul_sum,hGuard]
    by_cases hs : support.map R.π.symm.toEmbedding ⊆ (oneBadReadBasis (split := split) (bad := bad) first).unchecked
    · simpa only [support,if_pos hs] using hBound
    · simpa only [support,if_neg hs,mul_zero] using hBound
  · simp only [hActual,if_neg hHigh,Pi.zero_apply,Complex.zero_re,Finset.sum_const_zero,mul_zero]
    split
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        Q.originalNodeLiteralPlacedCharge_nonneg node (member j) split tracks cap F q s d all advance ξ G i l)
    · exact le_rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestOutsideTransport


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open HonestSourceEval HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate13_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate13_Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam past : ℕ} {C : TargetCircuit} {V : ClassicalVerifier} {x : Str}
variable {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {R : NativeCCZRun v depth ambient} {member : cvqcPrivate13_Roots R → CCZPublicMembers depth}

/-- Change the reference private order used to index a physical family.
The occupied slots and its genuine witnesses come from the common ledger. -/
def reorder (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
    (orders : List Bool) (hLength : orders.length = R.roster.length) :
    OriginalCCZPhysicalBoundaryFamily (R.withSecrets R.π orders hLength) member past V x start gates reports split tracks lam C :=
  ⟨L.originalJobs,L.witness,L.fresh,L.selected,L.pad⟩

theorem reorder_witness (L : OriginalCCZPhysicalBoundaryFamily R member past V x start gates reports split tracks lam C)
    (orders : List Bool) (hLength : orders.length = R.roster.length)
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions v)) :
    (L.reorder orders hLength).witness p = L.witness p := rfl

/-- The actual outside ket on the same physical ledger reads its own
prepared records after the reference order table changes. -/
theorem pureNodeOutside_reorder (j : cvqcPrivate13_Roots R) (node : CCZTreeNode depth)
    (L : OriginalCCZPhysicalBoundaryFamily R member (R.literalForestNodeEquiv (j,node)).val
      V x start gates reports split tracks lam C)
    (orders : List Bool) (hLength : orders.length = R.roster.length)
    (seed : R.originalCCZForestSlots lam C (R.literalForestNodeEquiv (j,node)).val member → Pad (Positions v))
    (hSlots : ∀ k : PreparationTreeKind,6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate13_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (fresh : cvqcPrivate13_Fresh v lam ambient C)
    (retired : cvqcPrivate13_Roots R → QState ambient) (blank : QState ambient)
    (a : R.OriginalCCZForestOutside (lam := lam) (C := C) member j node → Pad (Positions v)) :
    pureNodeOutside (R.withSecrets R.π orders hLength) member j node (L.reorder orders hLength)
      seed hSlots clear order fresh retired blank a =
    pureNodeOutside R member j node L seed hSlots clear order fresh retired blank a := rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHighIntegration


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate14_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate14_Order := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate14_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate14_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate14_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate14_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate14_Fresh (v lam ambient : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient

variable {v depth ambient lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun v depth ambient) (B : TargetAcceptedLayout v depth ambient lam C)
variable (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
variable (fresh : cvqcPrivate14_Fresh v lam ambient C)
variable (hFresh : ∀ i : cvqcPrivate14_Roots R, Disjoint (Set.range fresh) (Set.range (R.originalCCZReplayBlock B hJobs i).place))
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (j : cvqcPrivate14_Roots R) (node : CCZTreeNode depth)
variable (state : R.OriginalCCZForestVisibleState P) (blank : QState ambient)
private abbrev cvqcPrivate14_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate14_clock := start+cvqcPrivate14_rank R j node*cvqcPrivate14_Rounds
private abbrev cvqcPrivate14_Window := originalCCZForestOrderWindow (R.literalForestNodeEquiv (j,node)).isLt
private abbrev cvqcPrivate14_NodeRead (R : NativeCCZRun v depth ambient) (P : Prover) (start : ℕ) (j : cvqcPrivate14_Roots R) (node : CCZTreeNode depth)
    (H : cvqcPrivate14_Code v → Type*) := cvqcPrivate14_Order → Path P (cvqcPrivate14_clock R start j node) cvqcPrivate14_Rounds → cvqcPrivate14_Mask v → cvqcPrivate14_Syn v × cvqcPrivate14_Syn v → OriginalDecoderPauliTape v →
      (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → ℝ

private abbrev cvqcPrivate14_NodeLabels (R : NativeCCZRun v depth ambient) (P : Prover) (start : ℕ) (j : cvqcPrivate14_Roots R) (node : CCZTreeNode depth) :=
  cvqcPrivate14_Order × Path P (cvqcPrivate14_clock R start j node) cvqcPrivate14_Rounds × cvqcPrivate14_Mask v × (cvqcPrivate14_Syn v × cvqcPrivate14_Syn v) × OriginalDecoderPauliTape v

/-- The averaged stopped accepted read at one original visible prefix,
before summing over output strings. -/
def originalCCZForestHighPrefixRead {O : Type*} (H : cvqcPrivate14_Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : cvqcPrivate14_Code v) → H π → Fin (cvqcPrivate14_rank R j node) → cvqcPrivate14_Order)
    (actualWeight : (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → ℝ)
    (actual : (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → O → ℝ) (z : O) : ℝ :=
  let E := cvqcPrivate14_Window R j node
  (Fintype.card (cvqcPrivate14_Code v) : ℝ)⁻¹ * ∑ π : cvqcPrivate14_Code v,
    (Fintype.card (Fin R.nodes → cvqcPrivate14_Order) : ℝ)⁻¹ * ∑ a : Fin R.nodes → cvqcPrivate14_Order, ∑ h : H π,
      if (E a).1 = recover π h then actualWeight π h a * actual π h a z else 0

/-- The total accepted high mass at one original visible prefix,
averaged over the original uniform private code and order fields. -/
def originalCCZForestHighPrefixMass (H : cvqcPrivate14_Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : cvqcPrivate14_Code v) → H π → Fin (cvqcPrivate14_rank R j node) → cvqcPrivate14_Order)
    (actualWeight : (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → ℝ)
    (read : cvqcPrivate14_NodeRead R P start j node H) : ℝ :=
  let E := cvqcPrivate14_Window R j node
  (Fintype.card (cvqcPrivate14_Code v) : ℝ)⁻¹ * (∑ m : cvqcPrivate14_Order, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π : cvqcPrivate14_Code v,
    (Fintype.card (Fin R.nodes → cvqcPrivate14_Order) : ℝ)⁻¹ * ∑ a : Fin R.nodes → cvqcPrivate14_Order, ∑ h : H π,
      if (E a).1 = recover π h then actualWeight π h a * read m raw q s d π h a else 0)

/-- Summing actual outputs at the original stopped prefix is exactly
the raw and Pauli mass used by the physical high bound. -/
theorem originalCCZForestHighPrefixRead_total {O : Type*} [Fintype O] (H : cvqcPrivate14_Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : cvqcPrivate14_Code v) → H π → Fin (cvqcPrivate14_rank R j node) → cvqcPrivate14_Order)
    (actualWeight : (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → ℝ)
    (actual : (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → O → ℝ)
    (read : cvqcPrivate14_NodeRead R P start j node H)
    (hActual : ∀ π h a, (∑ z, actual π h a z) = ∑ m : cvqcPrivate14_Order, ∑ raw, ∑ q, ∑ s, ∑ d, read m raw q s d π h a) :
    (∑ z, R.originalCCZForestHighPrefixRead j node H recover actualWeight actual z) =
      R.originalCCZForestHighPrefixMass start j node H recover actualWeight read := by
  let E := cvqcPrivate14_Window R j node
  let D := cvqcPrivate14_NodeLabels R P start j node
  let U := Fin R.nodes → cvqcPrivate14_Order
  let codeAvg := (Fintype.card (cvqcPrivate14_Code v) : ℝ)⁻¹
  let orderAvg := (Fintype.card U : ℝ)⁻¹
  let f (π : cvqcPrivate14_Code v) (h : H π) (a : U) (t : D) := read t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 π h a
  let cell (π : cvqcPrivate14_Code v) (h : H π) (a : U) (t : D) :=
    if (E a).1 = recover π h then actualWeight π h a * f π h a t else 0
  have hRow (π : cvqcPrivate14_Code v) (h : H π) (a : U) :
      (∑ z : O, if (E a).1 = recover π h then actualWeight π h a * actual π h a z else 0) = ∑ t : D, cell π h a t := by
    by_cases hs : (E a).1 = recover π h
    · simp only [hs,if_true,cell,← Finset.mul_sum]
      apply congrArg (actualWeight π h a * ·)
      rw [hActual]
      simp only [D,cvqcPrivate14_NodeLabels,Fintype.sum_prod_type,f]
    · simp only [cell,if_neg hs,Finset.sum_const_zero]
  calc
    _ = codeAvg * ∑ π : cvqcPrivate14_Code v, orderAvg * ∑ a : U, ∑ h : H π, ∑ t : D, cell π h a t := by
      simp only [originalCCZForestHighPrefixRead,codeAvg,orderAvg,← Finset.mul_sum]
      rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
      apply congrArg (codeAvg * ·)
      apply congrArg (orderAvg * ·)
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
      exact Finset.sum_congr rfl fun h _ => hRow π h a
    _ = codeAvg * ∑ t : D, ∑ π : cvqcPrivate14_Code v, orderAvg * ∑ a : U, ∑ h : H π, cell π h a t := by
      apply congrArg (codeAvg * ·)
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
    _ = _ := by simp only [D,U,E,cvqcPrivate14_NodeLabels,Fintype.sum_prod_type,cell,f,codeAvg,orderAvg,originalCCZForestHighPrefixMass]

/-- The actual code- and order-dependent stopped terms at this one
visible prefix are all charged to its original physical reference.
The inherited clear weights use a common envelope inside each code,
and the earlier private orders are recovered before the current mean. -/
def OriginalCCZForestHighPrefixMassSpec (bad : Fin 14) (H : cvqcPrivate14_Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : cvqcPrivate14_Code v) → H π → Fin (cvqcPrivate14_rank R j node) → cvqcPrivate14_Order)
    (weight : (π : cvqcPrivate14_Code v) → H π → ℝ)
    (actualWeight : (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → ℝ)
    (read : cvqcPrivate14_NodeRead R P start j node H) : Prop :=
  let k := cvqcPrivate14_rank R j node
  let E := cvqcPrivate14_Window R j node
  let δ := (2/3 : ℝ)^(3^v)
  let rate := (Fintype.card cvqcPrivate14_Order : ℝ)⁻¹
  let geom := R.originalCCZForestPlace B hJobs hRoster fresh hFresh
  (∀ π h, 0 ≤ weight π h) → (∀ π, (∑ h, weight π h) ≤ 1) →
  (∀ π h a, actualWeight π h a ≤ weight π h) →
  (∀ m raw q s d π h a, 0 ≤ read m raw q s d π h a) →
  (∀ m raw q s d π h a, P.steps.length < cvqcPrivate14_clock R start j node+154 → read m raw q s d π h a = 0) →
  (∀ m raw q s d π h (f : Fin (R.nodes-(k+1)) → cvqcPrivate14_Order),
    rate * ∑ o : cvqcPrivate14_Order, read m raw q s d π h (E.symm (recover π h,o,f)) ≤
      if originalNodeHighUnchecked v split bad q s d π then
        rate * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
          split tracks start gates reports cap j node state blank m raw q s d
      else 0) →
  originalCCZForestHighPrefixMass R start j node H recover actualWeight read ≤
    if cvqcPrivate14_clock R start j node+154 ≤ P.steps.length then rate^k * (δ * R.originalCCZForestVisibleBudget P geom k state blank) else 0

/-- Combine the original order window and the literal trap budget at a
visible prefix. Missing final Bell replies contribute zero. -/
theorem originalCCZForestHighPrefixMass_le (bad : Fin 14) (H : cvqcPrivate14_Code v → Type*) [∀ π, Fintype (H π)]
    (recover : (π : cvqcPrivate14_Code v) → H π → Fin (cvqcPrivate14_rank R j node) → cvqcPrivate14_Order)
    (weight : (π : cvqcPrivate14_Code v) → H π → ℝ)
    (actualWeight : (π : cvqcPrivate14_Code v) → H π → (Fin R.nodes → cvqcPrivate14_Order) → ℝ)
    (read : cvqcPrivate14_NodeRead R P start j node H) :
    R.OriginalCCZForestHighPrefixMassSpec B hJobs hRoster fresh hFresh split tracks start gates reports cap j node state blank
      bad H recover weight actualWeight read := by
  delta OriginalCCZForestHighPrefixMassSpec
  intro k E δ rate geom hWeight hSum hDom hNonneg hEmpty hCurrent
  by_cases hLen : cvqcPrivate14_clock R start j node+154 ≤ P.steps.length
  · let charge (m : cvqcPrivate14_Order) (raw : Path P (cvqcPrivate14_clock R start j node) cvqcPrivate14_Rounds) (q : cvqcPrivate14_Mask v) (s : cvqcPrivate14_Syn v × cvqcPrivate14_Syn v)
        (d : OriginalDecoderPauliTape v) (π : cvqcPrivate14_Code v) :=
      if originalNodeHighUnchecked v split bad q s d π then
        rate * R.originalCCZForestLiteralHighCharge B hJobs hRoster fresh hFresh
          split tracks start gates reports cap j node state blank m raw q s d else 0
    let mass (m : cvqcPrivate14_Order) (raw : Path P (cvqcPrivate14_clock R start j node) cvqcPrivate14_Rounds) (q : cvqcPrivate14_Mask v) (s : cvqcPrivate14_Syn v × cvqcPrivate14_Syn v)
        (d : OriginalDecoderPauliTape v) (π : cvqcPrivate14_Code v) (_ : H π) := charge m raw q s d π
    have hCut (m : cvqcPrivate14_Order) (raw : Path P (cvqcPrivate14_clock R start j node) cvqcPrivate14_Rounds) (q : cvqcPrivate14_Mask v) (s : cvqcPrivate14_Syn v × cvqcPrivate14_Syn v)
        (d : OriginalDecoderPauliTape v) (π : cvqcPrivate14_Code v) :=
      originalCCZForestHighOrderEnvelope_le (R.literalForestNodeEquiv (j,node)).isLt (recover π) (weight π)
        (mass m raw q s d π) (actualWeight π) (read m raw q s d π) (hWeight π) (hDom π) (hNonneg m raw q s d π)
        (hCurrent m raw q s d π)
    have hLiteral := R.originalCCZForestLiteralFirstHigh_allMembers_le B hJobs hRoster fresh hFresh
      split tracks start gates reports cap j node state blank bad H weight mass hWeight hSum
      (fun _ _ _ _ _ _ _ hn => (Nat.not_lt_of_ge hLen hn).elim) (fun _ _ _ _ _ _ _ => le_rfl)
    rw [if_pos hLen]
    calc
      _ ≤ (Fintype.card (cvqcPrivate14_Code v) : ℝ)⁻¹ * (∑ m : cvqcPrivate14_Order, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π : cvqcPrivate14_Code v,
          rate^k * ∑ h : H π, weight π h * mass m raw q s d π h) := by
        unfold originalCCZForestHighPrefixMass
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun raw _ => Finset.sum_le_sum fun q _ =>
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun π _ => hCut m raw q s d π
      _ = rate^k * ((Fintype.card (cvqcPrivate14_Code v) : ℝ)⁻¹ * (∑ m : cvqcPrivate14_Order, ∑ raw, ∑ q, ∑ s, ∑ d, ∑ π : cvqcPrivate14_Code v,
          ∑ h : H π, weight π h * mass m raw q s d π h)) := by
        simp only [← Finset.mul_sum]
        rw [mul_left_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLiteral (by dsimp [rate]; positivity)
  · simp only [originalCCZForestHighPrefixMass,if_neg hLen,hEmpty _ _ _ _ _ _ _ _ (Nat.lt_of_not_ge hLen),mul_zero,ite_self,
      Finset.sum_const_zero,le_refl]

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


