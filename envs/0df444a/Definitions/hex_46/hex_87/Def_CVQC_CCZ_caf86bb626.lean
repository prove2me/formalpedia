-- Prove2me | Definitions.hex_46.hex_87.Def_CVQC_CCZ_caf86bb626
-- name    : CVQC_CCZ_caf86bb626
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T08:06:30.609514+00:00
-- url     : https://prove2.me/theorems/4687b3ed-e1aa-50ba-95b2-9d10a6810b6a
-- title:
--   CCZ Original Forest Visible Transport
-- statement:
--   - **CCZ Original Forest Visible Transport.** The original public node messages depend only on the selected physical packet assignment and the literal transcript clock.
--   - **CCZ Original Forest Weight Envelope.** The startup refinement that supplies the actual prepared family and original normalized clear column on an entire hidden trajectory.
--   - **CCZ Original Forest Hidden Transport.** The actual visible fields selecting the strict refinement alphabet are common for every private code and order table on this chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolCCZOriginalForestVisibleTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestVisibleTransport.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestWeightEnvelope](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestWeightEnvelope.lean), [Lem_QSampVerif_ProtocolCCZOriginalForestHiddenTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestHiddenTransport.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolCCZOriginalForestVisibleTransport.lean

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

import Definitions.hex_01.hex_92.Def_CVQC_CCZ_e0dacab20d
import Definitions.hex_fb.hex_77.Def_CVQC_CCZ_5a6ec44e83
import Definitions.hex_70.hex_ad.Def_CVQC_CCZ_f02fd98bbe


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestVisibleTransport


set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open NativeProgramEncoding OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

namespace CCZGlobalPreparationLayout

/-- The original public node messages depend only on the selected
physical packet assignment and the literal transcript clock. -/
theorem originalCCZSelectedNodeNext_eq_of_place {v depth ambient : ℕ}
    {before after before' after' : List PreparationTreeKind}
    (L : CCZGlobalPreparationLayout v depth ambient before after)
    (M : CCZGlobalPreparationLayout v depth ambient before' after') (hPlace : L.place = M.place)
    (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ) :
    L.originalCCZSelectedNodeNext node member split tracks start gates reports cap =
      M.originalCCZSelectedNodeNext node member split tracks start gates reports cap := by
  funext t
  unfold originalCCZSelectedNodeNext
  by_cases hk : t.length-start < cczDistillationNodeRounds
  · rw [dif_pos hk,dif_pos hk]
    have h := L.roundEval_eq_of_place M hPlace split tracks node member ⟨t.length-start,hk⟩
    have code_eq {a b : EvalCircuit} (e : a = b) (ha : a.N ≤ ambient) (hb : b.N ≤ ambient) :
        evalProgram ambient gates reports a ha = evalProgram ambient gates reports b hb := by
      cases e
      rfl
    exact congrArg (List.take cap) (code_eq h _ _)
  · rw [dif_neg hk,dif_neg hk]

end CCZGlobalPreparationLayout

namespace NativeCCZRun

private abbrev cvqcPrivate1_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate1_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate1_Roots R → Fin (14^depth) → Bool
private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds

variable {v depth ambient : ℕ} {R T : NativeCCZRun v depth ambient} {P : Prover}

/-- The same visible operator and original physical records on the
reindexed roots of another original run with the same job plan. -/
def OriginalCCZForestVisibleState.rebase (state : R.OriginalCCZForestVisibleState P) (jobs : R.jobs = T.jobs) :
    T.OriginalCCZForestVisibleState P :=
  let e := R.originalCCZRootIndexEquiv T jobs
  ⟨state.prior,state.member ∘ e.symm,state.retired ∘ e.symm,state.operator⟩

theorem originalCCZForestCurrentMember_rebase (jobs : R.jobs = T.jobs)
    (member : cvqcPrivate1_Roots R → CCZPublicMembers depth) (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth)
    (m : Fin 14 → Fin 3 → Bool) :
    let e := R.originalCCZRootIndexEquiv T jobs
    currentMember T (member ∘ e.symm) (e j) node m = (currentMember R member j node m) ∘ e.symm := by
  cases R
  cases T
  cases jobs
  rfl

theorem originalCCZForestVisibleFieldsAt_rebase (jobs : R.jobs = T.jobs)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap k : ℕ)
    (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth) (state : R.OriginalCCZForestVisibleState P)
    (a : OriginalCCZVisibleCell v P start k) :
    let e := R.originalCCZRootIndexEquiv T jobs
    (R.rootAt j).layout.place = (T.rootAt (e j)).layout.place →
    originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (j,node) state a =
      originalCCZForestVisibleFieldsAt split tracks start gates reports cap k (e j,node) (state.rebase jobs) a := by
  intro e hPlace
  let member := currentMember R state.member j node a.2.1
  let target := currentMember T (state.rebase jobs).member (e j) node a.2.1
  have hm : target (e j) = member j := by
    unfold target
    rw [show (state.rebase jobs).member = state.member ∘ e.symm from rfl,originalCCZForestCurrentMember_rebase]
    exact congrArg member (e.symm_apply_apply j)
  let clock := start+k*cvqcPrivate1_Rounds
  change NativePacketPathFields.adaptive P
      ((R.rootAt j).layout.originalCCZSelectedNodeNext node (member j) split tracks clock gates reports cap)
      clock cvqcPrivate1_Rounds a.1 state.prior =
    NativePacketPathFields.adaptive P
      ((T.rootAt (e j)).layout.originalCCZSelectedNodeNext node (target (e j)) split tracks clock gates reports cap)
      clock cvqcPrivate1_Rounds a.1 state.prior
  rw [hm,(R.rootAt j).layout.originalCCZSelectedNodeNext_eq_of_place (T.rootAt (e j)).layout hPlace]

theorem originalCCZNodeBadIndex_rebase (jobs : R.jobs = T.jobs) (leaf : cvqcPrivate1_Leaf R) (j : cvqcPrivate1_Roots R) (node : CCZTreeNode depth) :
    let e := R.originalCCZRootIndexEquiv T jobs
    T.originalCCZNodeBadIndex (leaf ∘ e.symm) (e j) node = R.originalCCZNodeBadIndex leaf j node := by
  intro e
  unfold originalCCZNodeBadIndex
  rw [Function.comp_apply,e.symm_apply_apply]

variable (R)
variable (code : Equiv.Perm (Positions v)) (orders : List Bool) (hLength : orders.length = R.roster.length)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (start gates reports cap : ℕ)
variable (leaf : cvqcPrivate1_Leaf R)

private abbrev cvqcPrivate1_secretRun := R.withSecrets code orders hLength

/-- A single visible update uses the same original native chronology,
retired reports, and ciphertext map throughout the private key family. -/
theorem originalCCZForestVisibleAt_withSecrets (k : ℕ) (addr : cvqcPrivate1_Roots R × CCZTreeNode depth)
    (state : R.OriginalCCZForestVisibleState P) (a : OriginalCCZVisibleCell v P start k) :
    let T := cvqcPrivate1_secretRun R code orders hLength
    (originalCCZForestVisibleAt split tracks start gates reports cap leaf k addr state a).rebase (T := T) rfl =
      originalCCZForestVisibleAt (R := T) split tracks start gates reports cap leaf k addr (state.rebase (T := T) rfl) a := by
  obtain ⟨j,node⟩ := addr
  obtain ⟨a,m,q,s,d,i,l,b⟩ := a
  rfl

/-- After any literal history, the actual code and order family carries
one common visible original forest state. -/
theorem originalCCZForestVisibleState_withSecrets (initial : R.OriginalCCZForestVisibleState P)
    (k : ℕ) (p : OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start) k) :
    let T := cvqcPrivate1_secretRun R code orders hLength
    (originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p).rebase (T := T) rfl =
      originalCCZForestVisibleState (R := T) split tracks start gates reports cap leaf (initial.rebase (T := T) rfl) k p := by
  intro T
  induction k with
  | zero =>
    rcases p with ⟨⟩
    rfl
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · have ht : k < T.nodes := hk
      simp only [originalCCZForestVisibleState,dif_pos hk,dif_pos ht,← ih p]
      exact R.originalCCZForestVisibleAt_withSecrets code orders hLength split tracks start gates reports cap leaf k _ _ a
    · have ht : ¬k < T.nodes := hk
      simp only [originalCCZForestVisibleState,dif_neg hk,dif_neg ht,ih p]

end NativeCCZRun

end

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestWeightEnvelope


set_option autoImplicit false
set_option maxHeartbeats 380000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate2_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate2_Roots R → Fin (14^depth) → Bool
private abbrev cvqcPrivate2_Clear {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :=
  cvqcPrivate2_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate2_Order := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate2_Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient : ℕ} {R : NativeCCZRun v depth ambient} {P : Prover}
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : cvqcPrivate2_Leaf R) (initial : R.OriginalCCZForestVisibleState P)

/-- The startup refinement that supplies the actual prepared family
and original normalized clear column on an entire hidden trajectory. -/
def originalCCZForestHiddenInitial (H : Type) :
    (k : ℕ) → (p : cvqcPrivate2_Visible v P start k) →
      OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p → H
  | 0, (), h => h
  | k+1, (p,_), h => originalCCZForestHiddenInitial H k p h.1

/-- Nonnegative conditional plaintext refinements propagate the common
startup weight bound on each strict hidden trajectory. -/
theorem originalCCZForestHiddenWeight_mono (H : Type) [Fintype H] (base : H → cvqcPrivate2_Clear R)
    (hBase : ∀ h, R.OriginalCCZForestClearInvariant leaf 0 (base h))
    (actual envelope : H → ℝ) (hDom : ∀ h, actual h ≤ envelope h)
    (fallback : RegisterBasis v 3 → ℂ) (hFallback : nativePlainMass fallback = 1)
    (k : ℕ) (p : cvqcPrivate2_Visible v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base actual fallback k p h ≤
      originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base envelope fallback k p h := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact hDom h
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · simp only [originalCCZForestHiddenWeight,dif_pos hk]
      exact mul_le_mul_of_nonneg_right (ih p h.1)
        ((originalCCZForestHiddenLowWeight_subprobability split tracks start gates reports cap leaf initial
          H base hBase fallback hFallback k hk p a h.1).1 _)
    · simp only [originalCCZForestHiddenWeight,dif_neg hk,le_refl]

/-- Every strict hidden trajectory at a later prefix has zero weight
when the prover did not supply the last original node's Bell reply. -/
theorem originalCCZForestHiddenWeight_eq_zero_of_short (H : Type) (base : H → cvqcPrivate2_Clear R)
    (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ)
    (k : ℕ) (p : cvqcPrivate2_Visible v P start (k+1))
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H (k+1) p)
    (hShort : P.steps.length < start+(k+1)*cczDistillationNodeRounds) :
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback (k+1) p h = 0 := by
  obtain ⟨p,a⟩ := p
  by_cases hk : k < R.nodes
  · simp only [originalCCZForestHiddenWeight,dif_pos hk]
    apply mul_eq_zero_of_right
    unfold originalCCZForestHiddenLowWeight
    dsimp only
    refine if_neg fun hValid => (Nat.not_le_of_gt hShort) ?_
    have hWidth := hValid.1
    unfold originalCCZForestVisibleFields at hWidth
    have hLen := originalCCZForestVisibleWidth_length v P _ (start+k*cczDistillationNodeRounds) cap a.1 _ hWidth
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact hLen
  · simp only [originalCCZForestHiddenWeight,dif_neg hk]

theorem originalCCZForestHiddenWeight_eq_zero_of_unavailable (H : Type) (base : H → cvqcPrivate2_Clear R)
    (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ) (k : ℕ) (p : cvqcPrivate2_Visible v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p)
    (hEmpty : ¬(k = 0 ∨ start+k*cczDistillationNodeRounds ≤ P.steps.length)) :
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p h = 0 := by
  cases k with
  | zero => exact (hEmpty (Or.inl rfl)).elim
  | succ k =>
    exact originalCCZForestHiddenWeight_eq_zero_of_short split tracks start gates reports cap leaf initial H base weight fallback
      k p h (Nat.lt_of_not_ge fun hm => hEmpty (Or.inr hm))

/-- The strict decoded trajectory fixes the consumed order prefix as a
single function on its actual chronological positions. -/
theorem originalCCZForestHiddenCompatible_iff (H : Type) (orders : ℕ → cvqcPrivate2_Order)
    (k : ℕ) (p : cvqcPrivate2_Visible v P start k)
    (h : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let recovered (i : Fin k) := (originalNodeSelectedOrderEquiv
      (originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p h i)).symm
        (originalCCZForestDisclosedOrders start k p i)
    originalCCZForestHiddenCompatible split tracks start gates reports cap leaf initial H orders k p h ↔
      (fun i : Fin k => orders i.val) = recovered := by
  intro recovered
  exact ⟨fun h => funext h,fun h i => congrFun h i⟩

/-- The terminal order average retains each hidden history's inherited
weight at its own recovered original control tape. -/
theorem originalCCZForestTerminalControl_mean {H : Type*} [Fintype H] (k : ℕ)
    (recovered : H → (Fin k → cvqcPrivate2_Order)) (weight read : (Fin k → cvqcPrivate2_Order) → H → ℝ) :
    (Fintype.card (Fin k → cvqcPrivate2_Order) : ℝ)⁻¹ * (∑ o : Fin k → cvqcPrivate2_Order, ∑ h : H,
      if o = recovered h then weight o h * read o h else 0) =
      ((Fintype.card cvqcPrivate2_Order : ℝ)⁻¹)^k * ∑ h : H, weight (recovered h) h * read (recovered h) h := by
  rw [Finset.sum_comm]
  simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,inv_pow]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun h _ => ?_)
  rw [Finset.sum_eq_single (recovered h)]
  · rw [if_pos rfl]
  · intro o _ ho
    exact if_neg ho
  · simp

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolCCZOriginalForestHiddenTransport


set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection Distillation NativeFixedTranscript CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate3_Roots {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate3_Leaf {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) := cvqcPrivate3_Roots R → Fin (14^depth) → Bool
private abbrev cvqcPrivate3_Clear {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient) :=
  cvqcPrivate3_Roots R → MagicSource depth → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate3_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate3_Visible (v : ℕ) (P : Prover) (start : ℕ) := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell v P start)

variable {v depth ambient : ℕ} {P : Prover} (R : NativeCCZRun v depth ambient)
variable (newCode : cvqcPrivate3_Code v) (orders : List Bool) (hLength : orders.length = R.roster.length)
variable (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
variable (start gates reports cap : ℕ) (leaf : cvqcPrivate3_Leaf R) (initial : R.OriginalCCZForestVisibleState P)

private abbrev cvqcPrivate3_T := R.withSecrets newCode orders hLength
private abbrev cvqcPrivate3_rebased := initial.rebase (T := cvqcPrivate3_T R newCode orders hLength) rfl
private abbrev cvqcPrivate3_state {R : NativeCCZRun v depth ambient} (leaf : cvqcPrivate3_Leaf R)
    (initial : R.OriginalCCZForestVisibleState P) (k : ℕ) (p : cvqcPrivate3_Visible v P start k) :=
  originalCCZForestVisibleState split tracks start gates reports cap leaf initial k p

/-- The actual visible fields selecting the strict refinement alphabet
are common for every private code and order table on this chart. -/
theorem originalCCZForestVisibleFields_withSecrets (k : ℕ) (hk : k < R.nodes)
    (p : cvqcPrivate3_Visible v P start k) (a : OriginalCCZVisibleCell v P start k) :
    let T := R.withSecrets newCode orders hLength
    let ht : k < T.nodes := hk
    originalCCZForestVisibleFields split tracks start gates reports cap k hk
      (cvqcPrivate3_state split tracks start gates reports cap leaf initial k p) a =
    originalCCZForestVisibleFields (R := T) split tracks start gates reports cap k ht
      (cvqcPrivate3_state split tracks start gates reports cap leaf (cvqcPrivate3_rebased R newCode orders hLength initial) k p) a := by
  intro T ht
  have hState := R.originalCCZForestVisibleState_withSecrets newCode orders hLength split tracks start gates reports cap leaf initial k p
  dsimp only at hState
  refine Eq.trans ?_ (congrArg (fun s : T.OriginalCCZForestVisibleState P =>
    originalCCZForestVisibleFields (R := T) split tracks start gates reports cap k ht s a) hState)
  let addr := R.literalForestNodeEquiv.symm ⟨k,hk⟩
  change originalCCZForestVisibleFieldsAt split tracks start gates reports cap k addr
      (cvqcPrivate3_state split tracks start gates reports cap leaf initial k p) a =
    originalCCZForestVisibleFieldsAt (R := T) split tracks start gates reports cap k addr
      ((cvqcPrivate3_state split tracks start gates reports cap leaf initial k p).rebase (T := T) rfl) a
  rfl

/-- For a fixed code, the actual strict hidden trajectory type is
independent of the unopened and already recovered private orders. -/
theorem originalCCZForestHiddenPrefix_withSecrets (π : cvqcPrivate3_Code v) (H : Type)
    (k : ℕ) (p : cvqcPrivate3_Visible v P start k) :
    let T := R.withSecrets newCode orders hLength
    OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p =
      OriginalCCZForestHiddenPrefix (R := T) split tracks start gates reports cap leaf
        (cvqcPrivate3_rebased R newCode orders hLength initial) π H k p := by
  intro T
  induction k with
  | zero =>
    rcases p with ⟨⟩
    rfl
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    by_cases hk : k < R.nodes
    · have ht : k < T.nodes := hk
      simp only [OriginalCCZForestHiddenPrefix,dif_pos hk,dif_pos ht,ih p]
      have hf := R.originalCCZForestVisibleFields_withSecrets newCode orders hLength split tracks start gates reports cap leaf initial k hk p a
      let i := R.literalForestNodeEquiv.symm ⟨k,hk⟩
      exact congrArg (fun F =>
        OriginalCCZForestHiddenPrefix (R := T) split tracks start gates reports cap leaf (cvqcPrivate3_rebased R newCode orders hLength initial) π H k p ×
          OriginalCCZNodeRefinement split tracks π cap F (nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1))
            (R.originalCCZNodeBadIndex leaf i.1 i.2)) hf
    · have ht : ¬k < T.nodes := hk
      simp only [OriginalCCZForestHiddenPrefix,dif_neg hk,dif_neg ht,ih p]

private abbrev cvqcPrivate3_fieldAt {R : NativeCCZRun v depth ambient} (leaf : cvqcPrivate3_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (k : ℕ) (hk : k < R.nodes) (p : cvqcPrivate3_Visible v P start k) (a : OriginalCCZVisibleCell v P start k) :=
  originalCCZForestVisibleFields split tracks start gates reports cap k hk
    (cvqcPrivate3_state split tracks start gates reports cap leaf initial k p) a

private abbrev cvqcPrivate3_badAt (k : ℕ) (hk : k < R.nodes) :=
  let i := R.literalForestNodeEquiv.symm ⟨k,hk⟩
  R.originalCCZNodeBadIndex leaf i.1 i.2

private abbrev cvqcPrivate3_rawAt (F : NativePacketPathFields P.n) := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)

private abbrev cvqcPrivate3_Hidden {R : NativeCCZRun v depth ambient} (leaf : cvqcPrivate3_Leaf R) (initial : R.OriginalCCZForestVisibleState P)
    (π : cvqcPrivate3_Code v) (H : Type) (k : ℕ) (p : cvqcPrivate3_Visible v P start k) :=
  OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial π H k p

private theorem cvqcPrivate3_transfer_fields {A B C D X Y : Type}
    (before : X ≃ A × B) (after : Y ≃ C × D) (previous : A ≃ C) (localMap : B ≃ D) (x : X) :
    after ((before.trans ((previous.prodCongr localMap).trans after.symm)) x) =
      (previous (before x).1,localMap (before x).2) :=
  after.apply_symm_apply _

private abbrev cvqcPrivate3_OrdersRun := R.withSecrets R.π orders hLength
private abbrev cvqcPrivate3_Old (H : Type) (k : ℕ) (p : cvqcPrivate3_Visible v P start k) :=
  cvqcPrivate3_Hidden split tracks start gates reports cap leaf initial R.π H k p
private abbrev cvqcPrivate3_New (H : Type) (k : ℕ) (p : cvqcPrivate3_Visible v P start k) :=
  cvqcPrivate3_Hidden (R := cvqcPrivate3_OrdersRun R orders hLength) split tracks start gates reports cap leaf
    (cvqcPrivate3_rebased R R.π orders hLength initial) R.π H k p

/-- A fixed-code transport carries exactly the original startup label,
strict decoded labels, normalized plaintext, and conditional weights. -/
theorem originalCCZForestHiddenReindexOnOrders_exists (H : Type) (k : ℕ) (hk : k ≤ R.nodes) (p : cvqcPrivate3_Visible v P start k) :
    let T := cvqcPrivate3_OrdersRun R orders hLength
    let initial' := cvqcPrivate3_rebased R R.π orders hLength initial
    ∃ e : cvqcPrivate3_Old R split tracks start gates reports cap leaf initial H k p ≃ cvqcPrivate3_New R orders hLength split tracks start gates reports cap leaf initial H k p,
    ∀ z, let z' := e z
      originalCCZForestHiddenInitial split tracks start gates reports cap leaf initial H k p z =
        originalCCZForestHiddenInitial (R := T) split tracks start gates reports cap leaf initial' H k p z' ∧
      originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z =
        originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p z' ∧
      ∀ (base : H → cvqcPrivate3_Clear R) (weight : H → ℝ) (fallback : RegisterBasis v 3 → ℂ),
        originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z =
          originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p z' ∧
        originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p z =
          originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p z' := by
  induction k with
  | zero =>
    rcases p with ⟨⟩
    exact ⟨Equiv.refl H,fun _ => ⟨rfl,rfl,fun _ _ _ => ⟨rfl,rfl⟩⟩⟩
  | succ k ih =>
    obtain ⟨p,a⟩ := p
    intro T initial'
    have h : k < R.nodes := hk
    have ht : k < T.nodes := h
    obtain ⟨earlier,hEarlier⟩ := ih h.le p
    let i := R.literalForestNodeEquiv.symm ⟨k,h⟩
    let bad := cvqcPrivate3_badAt R leaf k h
    let F := cvqcPrivate3_fieldAt split tracks start gates reports cap leaf initial k h p a
    let F' := cvqcPrivate3_fieldAt (R := T) split tracks start gates reports cap leaf initial' k ht p a
    have hF : F = F' := R.originalCCZForestVisibleFields_withSecrets R.π orders hLength split tracks start gates reports cap leaf initial k h p a
    let X := OriginalCCZNodeRefinement split tracks R.π cap F (cvqcPrivate3_rawAt cap F) bad
    let Y := OriginalCCZNodeRefinement split tracks R.π cap F' (cvqcPrivate3_rawAt cap F') bad
    let before := originalCCZForestHiddenSnocEquiv split tracks start gates reports cap leaf initial R.π H k p a h
    let after := originalCCZForestHiddenSnocEquiv (R := T) split tracks start gates reports cap leaf initial' R.π H k p a ht
    let hLocal : X = Y := congrArg (fun G => OriginalCCZNodeRefinement split tracks R.π cap G (cvqcPrivate3_rawAt cap G) bad) hF
    let localMap := Equiv.cast hLocal
    let e := before.trans ((earlier.prodCongr localMap).trans after.symm)
    refine ⟨e,?_⟩
    intro z z'
    let chosen := originalCCZForestChosenRefinement split tracks start gates reports cap leaf initial R.π H k p a h z
    let chosen' := originalCCZForestChosenRefinement (R := T) split tracks start gates reports cap leaf initial' R.π H k p a ht z'
    have hb : before z = (z.1,chosen) := rfl
    have ha : after z' = (z'.1,chosen') := rfl
    let transport (u : cvqcPrivate3_Old R split tracks start gates reports cap leaf initial H k p × X) :
        cvqcPrivate3_New R orders hLength split tracks start gates reports cap leaf initial H k p × Y :=
      (earlier u.1,localMap u.2)
    have hMove : after z' = transport (before z) := cvqcPrivate3_transfer_fields before after earlier localMap z
    have hSelect : transport (before z) = transport (z.1,chosen) := congrArg transport hb
    have hp : (z'.1,chosen') = transport (z.1,chosen) := (ha.symm.trans hMove).trans hSelect
    let TargetPair := cvqcPrivate3_New R orders hLength split tracks start gates reports cap leaf initial H k p × Y
    have hFirst : z'.1 = earlier z.1 := congrArg (fun u : TargetPair => u.1) hp
    have hSecond : chosen' = localMap chosen := congrArg (fun u : TargetPair => u.2) hp
    have hParts := And.intro hFirst (hSecond.trans (Equiv.cast_apply hLocal chosen))
    have hSource := (hEarlier z.1).1
    dsimp only at hSource
    have hSource' := congrArg (originalCCZForestHiddenInitial (R := T) split tracks start gates reports cap leaf initial' H k p) hParts.1.symm
    have hLabels := (hEarlier z.1).2.1
    dsimp only at hLabels
    let oldLabels := originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z.1
    let oldLabels' := originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p z'.1
    have hOldLabels : oldLabels = oldLabels' := hLabels.trans (congrArg
      (originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p) hParts.1.symm)
    let transportLabel (G G' : NativePacketPathFields P.n) (he : G = G')
        (a : OriginalCCZNodeRefinement split tracks R.π cap G (cvqcPrivate3_rawAt cap G) bad) :
        originalCCZNodeRefinementLabels (bad := bad) a = originalCCZNodeRefinementLabels (bad := bad)
          (cast (congrArg (fun F => OriginalCCZNodeRefinement split tracks R.π cap F (cvqcPrivate3_rawAt cap F) bad) he) a) := by
      cases he
      rfl
    have hLabel : originalCCZNodeRefinementLabels (bad := bad) chosen = originalCCZNodeRefinementLabels (bad := bad) chosen' :=
      (transportLabel F F' hF chosen).trans (congrArg (originalCCZNodeRefinementLabels (bad := bad)) hParts.2.symm)
    refine ⟨hSource.trans hSource',?_,?_⟩
    · simp only [originalCCZForestHiddenLabels,dif_pos h,dif_pos ht]
      let join (head : Fin 14 → UseDecodedRecord) (tail : Fin k → Fin 14 → UseDecodedRecord) :
          Fin (k+1) → Fin 14 → UseDecodedRecord := Fin.lastCases (motive := fun _ => Fin 14 → UseDecodedRecord) head tail
      exact congrArg₂ join (congrArg Prod.fst hLabel) hOldLabels
    · intro base weight fallback
      let prev := originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z.1
      let prev' := originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p z'.1
      let oldWeight := originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p z.1
      let oldWeight' := originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p z'.1
      have hOld := (hEarlier z.1).2.2 base weight fallback
      dsimp only at hOld
      have hPrev : prev = prev' := hOld.1.trans (congrArg
        (originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p) hParts.1.symm)
      have hOldWeight : oldWeight = oldWeight' := hOld.2.trans (congrArg
        (originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p) hParts.1.symm)
      let child (current : cvqcPrivate3_Clear R) (j : Fin 14) := current i.1 (i.2.childSource j)
      let q := a.2.2.1
      let s := a.2.2.2.1
      let d := a.2.2.2.2.1
      let keep (_ : (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)) := True
      let transported : OriginalCCZNodeRefinement split tracks R.π cap F' (cvqcPrivate3_rawAt cap F') bad :=
        cast (congrArg (fun G => OriginalCCZNodeRefinement split tracks R.π cap G (cvqcPrivate3_rawAt cap G) bad) hF) chosen
      have hChosen : chosen' = transported := hParts.2
      have hLocal := originalCCZNodeRefinement_cast split tracks R.π cap hF (rfl : bad = bad) q s d (child prev) fallback keep chosen
      dsimp only at hLocal
      have hp : originalCCZNodeRefinementParent split tracks R.π cap F (cvqcPrivate3_rawAt cap F) q s d (child prev) fallback chosen =
          originalCCZNodeRefinementParent split tracks R.π cap F' (cvqcPrivate3_rawAt cap F') q s d (child prev') fallback chosen' :=
        hLocal.2.1.trans (congrArg₂ (fun f z =>
          originalCCZNodeRefinementParent split tracks R.π cap F' (cvqcPrivate3_rawAt cap F') q s d f fallback z)
          (congrArg child hPrev) hChosen.symm)
      have hw : originalCCZNodeRefinementWeight split tracks R.π cap F (cvqcPrivate3_rawAt cap F) q s d (child prev) keep chosen =
          originalCCZNodeRefinementWeight split tracks R.π cap F' (cvqcPrivate3_rawAt cap F') q s d (child prev') keep chosen' :=
        hLocal.2.2.trans (congrArg₂ (fun f z =>
          originalCCZNodeRefinementWeight split tracks R.π cap F' (cvqcPrivate3_rawAt cap F') q s d f keep z)
          (congrArg child hPrev) hChosen.symm)
      refine ⟨?_,?_⟩
      · have hc := originalCCZForestHiddenClear_succ split tracks start gates reports cap leaf initial R.π H base fallback k h p a z
        have hc' := originalCCZForestHiddenClear_succ (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k ht p a z'
        let install (f : cvqcPrivate3_Clear R) (parent : RegisterBasis v 3 → ℂ) :=
          Function.update f i.1 (Function.update (f i.1) (.inr i.2) parent)
        exact hc.trans ((congrArg₂ install hPrev hp).trans hc'.symm)
      · simp only [originalCCZForestHiddenWeight,dif_pos h,dif_pos ht]
        refine congrArg₂ (· * ·) hOldWeight ?_
        unfold originalCCZForestHiddenLowWeight
        let low (G : NativePacketPathFields P.n) := originalCCZForestVisibleWidth v G cap ∧ originalCCZNodeLow v split q s d bad
        have he := congrArg low hF
        change (if low F then _ else 0) = (if low F' then _ else 0)
        by_cases hLow : low F
        · exact (if_pos hLow).trans (hw.trans (if_pos (Eq.mp he hLow)).symm)
        · have hn : ¬low F' := fun hx => hLow (Eq.mpr he hx)
          exact (if_neg hLow).trans (if_neg hn).symm

/-- The fixed-code equivalence between the hidden histories of the
same original ledger equipped with different order words. -/
def originalCCZForestHiddenReindexOnOrders (H : Type) (k : ℕ) (hk : k ≤ R.nodes) (p : cvqcPrivate3_Visible v P start k) :
    cvqcPrivate3_Old R split tracks start gates reports cap leaf initial H k p ≃ cvqcPrivate3_New R orders hLength split tracks start gates reports cap leaf initial H k p :=
  (R.originalCCZForestHiddenReindexOnOrders_exists orders hLength split tracks start gates reports cap leaf initial H k hk p).choose

/-- Opening a different order tape preserves the unguarded clear values. -/
theorem originalCCZForestHiddenValues_withOrders (H : Type) (base : H → cvqcPrivate3_Clear R) (weight : H → ℝ)
    (fallback : RegisterBasis v 3 → ℂ) (k : ℕ) (hk : k ≤ R.nodes) (p : cvqcPrivate3_Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let T := cvqcPrivate3_OrdersRun R orders hLength
    let initial' := cvqcPrivate3_rebased R R.π orders hLength initial
    let z' := R.originalCCZForestHiddenReindexOnOrders orders hLength split tracks start gates reports cap leaf initial H k hk p z
    originalCCZForestHiddenClear split tracks start gates reports cap leaf initial R.π H base fallback k p z =
      originalCCZForestHiddenClear (R := T) split tracks start gates reports cap leaf initial' R.π H base fallback k p z' ∧
    originalCCZForestHiddenWeight split tracks start gates reports cap leaf initial H base weight fallback k p z =
      originalCCZForestHiddenWeight (R := T) split tracks start gates reports cap leaf initial' H base weight fallback k p z' ∧
    originalCCZForestHiddenLabels split tracks start gates reports cap leaf initial H k p z =
      originalCCZForestHiddenLabels (R := T) split tracks start gates reports cap leaf initial' H k p z' := by
  have h := (R.originalCCZForestHiddenReindexOnOrders_exists orders hLength split tracks start gates reports cap leaf initial H k hk p).choose_spec z
  exact ⟨(h.2.2 base weight fallback).1,(h.2.2 base weight fallback).2,h.2.1⟩

/-- An order change preserves the startup label selecting the genuine graph family. -/
theorem originalCCZForestHiddenInitial_reindex (H : Type) (k : ℕ) (hk : k ≤ R.nodes) (p : cvqcPrivate3_Visible v P start k)
    (z : OriginalCCZForestHiddenPrefix split tracks start gates reports cap leaf initial R.π H k p) :
    let T := cvqcPrivate3_OrdersRun R orders hLength
    let initial' := cvqcPrivate3_rebased R R.π orders hLength initial
    let z' := R.originalCCZForestHiddenReindexOnOrders orders hLength split tracks start gates reports cap leaf initial H k hk p z
    originalCCZForestHiddenInitial split tracks start gates reports cap leaf initial H k p z =
      originalCCZForestHiddenInitial (R := T) split tracks start gates reports cap leaf initial' H k p z' :=
  ((R.originalCCZForestHiddenReindexOnOrders_exists orders hLength split tracks start gates reports cap leaf initial H k hk p).choose_spec z).1

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end


