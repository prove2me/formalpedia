-- Prove2me | Definitions.hex_b4.hex_06.Def_CVQC_GraphState_156323300f
-- name    : CVQC_GraphState_156323300f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:53:22.113703+00:00
-- url     : https://prove2.me/theorems/b406ecbe-3ee3-5087-baa5-92f6ca8a9c5d
-- title:
--   MBQC Original Coherent Physical History Reference
-- statement:
--   - **MBQC Original Coherent Physical History Reference.** The exact original charged physical cut has a reference pullback on the original joint live chart and its complete raw/Pauli outcomes.
--   - **MBQC Original Uniform Undo.** Every original graph inverse acts only on the live coordinates and hence preserves their canonical reference beside arbitrary ancillae.
--   - **MBQC Original Uniform Reference.** At an original whole-roster graph cut, the charged reference law preserves the maximally mixed live register with precisely the same external spectator density. The original public angle is arbitrary.
--   - **MBQC Original Uniform History.** A fixed family of references is exactly preserved by the sum over all the original raw and Pauli refinements of the complete graph.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalCoherentPhysicalHistoryReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCoherentPhysicalHistoryReference.lean), [Lem_QSampVerif_NativeMBQCOriginalUniformUndo](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalUniformUndo.lean), [Lem_QSampVerif_NativeMBQCOriginalUniformReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalUniformReference.lean), [Lem_QSampVerif_NativeMBQCOriginalUniformHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalUniformHistory.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCoherentPhysicalHistoryReference.lean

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

import Definitions.hex_9d.hex_e1.Def_CVQC_GraphState_077577a1c5


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCoherentPhysicalHistoryReference


set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 12300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate1_Density (plans : List MBQCCopyPlan) (S : Type*) (k : ℕ) :=
  Matrix (MBQCOriginalRosterBasis plans S k) (MBQCOriginalRosterBasis plans S k) ℂ

/-- The exact original charged physical cut has a reference pullback
on the original joint live chart and its complete raw/Pauli outcomes. -/
structure MBQCOriginalRosterCut.CoherentReferenceLaw {n k : ℕ} {plans : List MBQCCopyPlan}
    {S : Type*} [Fintype S] {s : RoundStep n} (D : MBQCOriginalRosterCut plans S k s)
    (L : ∀ raw, D.CoherentLaw raw) where
  pull : D.Angle → cvqcPrivate1_Density plans S (k+1) → cvqcPrivate1_Density plans S k
  density : ∀ a Ω, Ω.PosSemidef → (pull a Ω).PosSemidef ∧ (pull a Ω).trace = Ω.trace
  sum_raw : ∀ a u d b Ω,
    (∑ raw : Qubits s.outW.length, ∑ q : NativeMeasuredWord D.width × NativeMeasuredWord D.width,
      refMass Ω ((L raw).nextSide a u q d b).cipher) = refMass (pull a Ω) u.cipher

/-- Each original strict cut's reference is its true placed public
basis pullback. The dependent chart changes through the admitted
clock without changing the physical branch operators. -/
def mbqcOriginalRosterCuts_coherentReferenceLaw {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) :
    (mbqcOriginalRosterCuts plans S cap mode step k).CoherentReferenceLaw
      (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step) := by
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hCut : D = C := by unfold D C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let laws (raw : Qubits (step k).outW.length) : C.CoherentLaw raw := ⟨
    mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  let refLaw : C.CoherentReferenceLaw laws := ⟨
    mbqcOriginalRosterCutAt_coherentReference plans hk cap mode (step k),
    mbqcOriginalRosterCutAt_coherentReference_density plans hk cap mode (step k),
    mbqcOriginalRosterCutAt_coherentReference_eq plans hk cap mode (step k)⟩
  have hLaw (X : MBQCOriginalRosterCut plans S k (step k)) (he : X = C) :
      X.CoherentReferenceLaw (fun raw => he.symm ▸ laws raw) := by
    subst X
    exact refLaw
  exact hLaw D hCut

/-- The full original charged graph before its terminal response has
one common incoming reference on each fixed public angle word. Its
sum over all uninterrupted original ciphertext paths is exact for
every fixed Fourier choice and every prescribed decoded word. -/
theorem mbqcOriginalRosterCoherentCipherHistory_reference
    {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S] (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (decoded : ∀ j, NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans)
    (Ω : cvqcPrivate1_Density plans S (physicalReadPathEnd k h)) (hΩ : Ω.PosSemidef) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m (j : ℕ) := (D j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let advance (j : ℕ) (u : MBQCOriginalRosterCoherentSide n plans S j)
        (raw : R j) (q : NativeMeasuredWord (m j) × NativeMeasuredWord (m j)) (b : Bool) :=
      if hj : j < mbqcPlanEdgeRounds plans then
        (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hj cap mode step raw).nextSide (angle j) u q (decoded j) b
      else ⟨0,0,fun _ _ => 0⟩
    ∃ start : cvqcPrivate1_Density plans S k, start.PosSemidef ∧ start.trace = Ω.trace ∧
      ∀ (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : MBQCOriginalRosterCoherentSide n plans S k),
      (∑ p : mbqcOriginalCoherentCipherHistory R m k h,
        refMass Ω (p.run m advance k h b u).cipher) = refMass start u.cipher := by
  intro D m R advance
  let pull (j : ℕ) (ρ : cvqcPrivate1_Density plans S (j+1)) :=
    if hj : j < mbqcPlanEdgeRounds plans then
      (mbqcOriginalRosterCuts_coherentReferenceLaw (S := S) plans hj cap mode step).pull (angle j) ρ else 0
  refine mbqcOriginalCoherentCipherHistory_pull_reference
    (A := MBQCOriginalRosterBasis plans S) (X := fun j => MBQCOriginalRosterCoherentSide n plans S j)
    (R := R) (Out := Qubits n)
    m (fun _ u => u.cipher) advance k h pull ?_ ?_ Ω hΩ
  · intro j hj hJ ρ hρ
    have ht : j < mbqcPlanEdgeRounds plans := hJ.trans_le hk
    simp only [pull,dif_pos ht]
    exact (mbqcOriginalRosterCuts_coherentReferenceLaw (S := S) plans ht cap mode step).density (angle j) ρ hρ
  · intro j hj hJ u b ρ
    have ht : j < mbqcPlanEdgeRounds plans := hJ.trans_le hk
    simp only [pull,advance,dif_pos ht]
    exact (mbqcOriginalRosterCuts_coherentReferenceLaw (S := S) plans ht cap mode step).sum_raw
      (angle j) u (decoded j) b ρ

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformUndo


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate2_W := NativeMeasuredWord 1
private abbrev cvqcPrivate2_Copy (rows cols r : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take r) → Bool

private theorem cvqcPrivate2_undo_reference_from_chart {L B : Type*} [Fintype B]
    (enum : Fintype L) (E : L ≃ B) (V ρ : Matrix B B ℂ) (hV : V*ρ*Vᴴ = ρ)
    (U ρ₀ : Matrix L L ℂ) (hU : U = V.submatrix E E) (hρ : ρ₀ = ρ.submatrix E E) :
    let _ : Fintype L := enum
    U*ρ₀*Uᴴ = ρ₀ := by
  intro _
  rw [hU,hρ,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  exact congrArg (fun M : Matrix B B ℂ => M.submatrix E E) hV

private theorem cvqcPrivate2_horizontalPlacedUndo_live {rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (δ : ZMod 8) (Ω : Matrix S S ℂ) :
    let U := mbqcOriginalHorizontalPlacedUndo h S δ
    U * liveReference (cvqcPrivate2_Copy rows cols k) Ω * Uᴴ = liveReference (cvqcPrivate2_Copy rows cols k) Ω := by
  intro U
  let Rest := {v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) //
    v ≠ mbqcOriginalHorizontalRight h} → Bool
  let live : cvqcPrivate2_Copy rows cols k ≃ cvqcPrivate2_W × cvqcPrivate2_Copy rows cols (k+1) := mbqcOriginalHorizontalSplitLive h
  let split : cvqcPrivate2_Copy rows cols (k+1) ≃ Bool × Rest := Equiv.funSplitAt (mbqcOriginalHorizontalRight h) Bool
  let e : cvqcPrivate2_Copy rows cols k ≃ (Bool × Bool) × Rest := (live.trans ((Equiv.refl cvqcPrivate2_W).prodCongr split)).trans
    ((Equiv.prodAssoc cvqcPrivate2_W Bool Rest).symm.trans (nativeMBQCMeasuredPair.prodCongr (Equiv.refl Rest)))
  let E : MBQCOriginalCopyBasis rows cols S k ≃ (Bool × Bool) × (Rest × S) :=
    ((e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc (Bool × Bool) Rest S))
  have hE : (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S)) = E := by
    unfold mbqcOriginalHorizontalInputChart
    rw [mbqcOriginalHorizontalSplitLive_chart h S]
    ext p : 1
    rfl
  let A := mbqcHorizontalKnownUndo δ
  let ρ := liveReference (Bool × Bool) (liveReference Rest Ω)
  let V : Matrix ((Bool × Bool) × (Rest × S)) ((Bool × Bool) × (Rest × S)) ℂ :=
    A ⊗ₖ (1 : Matrix (Rest × S) (Rest × S) ℂ)
  have hU : U = V.submatrix E E := by
    unfold U mbqcOriginalHorizontalPlacedUndo
    rw [hE]
    ext p q
    by_cases he : (E p).2 = (E q).2 <;>
      simp only [Matrix.submatrix_apply,V,A,Matrix.kroneckerMap_apply,Matrix.one_apply,he,if_true,if_false]
  have hρ : liveReference (cvqcPrivate2_Copy rows cols k) Ω = ρ.submatrix E E :=
    (mbqcLiveReference_regroup e Ω).symm
  have hV : V*ρ*Vᴴ = ρ := liveReference_unitary A (mbqcHorizontalKnownUndo_rightGram δ) (liveReference Rest Ω)
  exact cvqcPrivate2_undo_reference_from_chart (inferInstance : Fintype (MBQCOriginalCopyBasis rows cols S k))
    E V ρ hV U (liveReference (cvqcPrivate2_Copy rows cols k) Ω) hU hρ

private theorem cvqcPrivate2_verticalPlacedUndo_live {rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (Ω : Matrix S S ℂ) :
    let U := mbqcOriginalVerticalPlacedUndo h S
    U * liveReference (cvqcPrivate2_Copy rows cols k) Ω * Uᴴ = liveReference (cvqcPrivate2_Copy rows cols k) Ω := by
  intro U
  let Vertex := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
  let top := mbqcOriginalVerticalEndpoints h 0
  have hNe : mbqcOriginalVerticalEndpoints h 1 ≠ top := by
    intro same
    have hRow := congrArg (fun a : Vertex => a.val.1.val) same
    change r+1 = r+0 at hRow
    omega
  let bottom : {u : Vertex // u ≠ top} := ⟨mbqcOriginalVerticalEndpoints h 1,hNe⟩
  let Rest := {v : {u : Vertex // u ≠ top} // v ≠ bottom} → Bool
  let e : cvqcPrivate2_Copy rows cols k ≃ (Bool × Bool) × Rest :=
    ((Equiv.prodUnique (cvqcPrivate2_Copy rows cols k) Unit).symm.trans (mbqcOriginalVerticalChart h Unit)).trans
      ((Equiv.refl (Bool × Bool)).prodCongr (Equiv.prodUnique Rest Unit))
  let E : MBQCOriginalCopyBasis rows cols S k ≃ (Bool × Bool) × (Rest × S) :=
    ((e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc (Bool × Bool) Rest S))
  have hE : mbqcOriginalVerticalChart h S = E := by
    ext p : 1
    rfl
  let A : Matrix (Bool × Bool) (Bool × Bool) ℂ := controlled pauliZ
  have hA : A * Aᴴ = 1 := by
    apply mul_eq_one_comm.mp
    ext ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [A,controlled,pauliZ,Matrix.mul_apply,Fintype.sum_prod_type]
  let ρ := liveReference (Bool × Bool) (liveReference Rest Ω)
  let V : Matrix ((Bool × Bool) × (Rest × S)) ((Bool × Bool) × (Rest × S)) ℂ :=
    A ⊗ₖ (1 : Matrix (Rest × S) (Rest × S) ℂ)
  have hU : U = V.submatrix E E := by
    unfold U mbqcOriginalVerticalPlacedUndo
    rw [hE]
    ext p q
    by_cases he : (E p).2 = (E q).2 <;>
      simp only [Matrix.submatrix_apply,V,A,Matrix.kroneckerMap_apply,Matrix.one_apply,he,if_true,if_false]
  have hρ : liveReference (cvqcPrivate2_Copy rows cols k) Ω = ρ.submatrix E E :=
    (mbqcLiveReference_regroup e Ω).symm
  have hV : V*ρ*Vᴴ = ρ := liveReference_unitary A hA (liveReference Rest Ω)
  exact cvqcPrivate2_undo_reference_from_chart (inferInstance : Fintype (MBQCOriginalCopyBasis rows cols S k))
    E V ρ hV U (liveReference (cvqcPrivate2_Copy rows cols k) Ω) hU hρ

/-- Every original graph inverse acts only on the live coordinates
and hence preserves their canonical reference beside arbitrary ancillae. -/
theorem mbqcOriginalCopyPlacedUndo_live {rows cols k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < (brickworkEdges rows cols).length) (angle : ℕ → ZMod 8)
    (correction : Fin rows → ZMod 4) (Ω : Matrix S S ℂ) :
    let U := mbqcOriginalCopyPlacedUndo rows cols S angle correction k
    U * liveReference (cvqcPrivate2_Copy rows cols k) Ω * Uᴴ = liveReference (cvqcPrivate2_Copy rows cols k) Ω := by
  intro U
  unfold U mbqcOriginalCopyPlacedUndo
  split
  · exact cvqcPrivate2_horizontalPlacedUndo_live _ _ Ω
  · exact cvqcPrivate2_verticalPlacedUndo_live _ Ω
  · rename_i h
    exact (Nat.not_le_of_gt hk (List.getElem?_eq_none_iff.mp h)).elim

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformReference


set_option autoImplicit false
set_option maxHeartbeats 8600000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate3_Live (plans : List MBQCCopyPlan) (k : ℕ) := ∀ j, MBQCOriginalRosterCopyWords plans k j

private abbrev cvqcPrivate3_Idle (plans : List MBQCCopyPlan) (k : ℕ) (i : Fin plans.length) :=
  ∀ j : {j : Fin plans.length // j ≠ i}, MBQCOriginalRosterCopyWords plans k j.val

private abbrev cvqcPrivate3_Copy (plans : List MBQCCopyPlan) (i : Fin plans.length) (t : ℕ) :=
  MBQCOriginalLiveVertex plans[i].shape.rows plans[i].shape.columns
    ((brickworkEdges plans[i].shape.rows plans[i].shape.columns).take t) → Bool

private def cvqcPrivate3_beforeLive (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    cvqcPrivate3_Live plans k ≃ cvqcPrivate3_Copy plans i r × cvqcPrivate3_Idle plans k i := by
  intro i r
  exact (Equiv.piSplitAt i _).trans
    ((Equiv.cast (congrArg (cvqcPrivate3_Copy plans i) (mbqcOriginalCopyProgress_current plans hk).1)).prodCongr (Equiv.refl _))

private def cvqcPrivate3_afterLive (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let i := mbqcOriginalEdgeCopy plans hk
    let r := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    cvqcPrivate3_Live plans (k+1) ≃ cvqcPrivate3_Copy plans i (r+1) × cvqcPrivate3_Idle plans k i := by
  intro i r
  let e := Equiv.piCongrRight (fun j : {a : Fin plans.length // a ≠ i} =>
    Equiv.cast (congrArg (cvqcPrivate3_Copy plans j.val) (mbqcOriginalCopyProgress_away plans hk j.val j.property)))
  exact (Equiv.piSplitAt i _).trans
    ((Equiv.cast (congrArg (cvqcPrivate3_Copy plans i) (mbqcOriginalCopyProgress_current plans hk).2)).prodCongr e)

private theorem cvqcPrivate3_beforeChart (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    mbqcOriginalRosterEdgeBefore plans S hk =
      (((cvqcPrivate3_beforeLive plans hk).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)) := by
  ext p : 1
  rfl

private theorem cvqcPrivate3_afterChart (plans : List MBQCCopyPlan) (S : Type*) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    mbqcOriginalRosterEdgeAfter plans S hk =
      (((cvqcPrivate3_afterLive plans hk).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)) := by
  ext p : 1
  rfl

/-- At an original whole-roster graph cut, the charged reference law
preserves the maximally mixed live register with precisely the same
external spectator density. The original public angle is arbitrary. -/
theorem mbqcOriginalRosterCutAt_coherentReference_live {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (a : (mbqcOriginalRosterCutAt plans S hk cap mode s).Angle) (Ω : Matrix S S ℂ) :
    mbqcOriginalRosterCutAt_coherentReference plans hk cap mode s a (liveReference (cvqcPrivate3_Live plans (k+1)) Ω) =
      liveReference (cvqcPrivate3_Live plans k) Ω := by
  let i := mbqcOriginalEdgeCopy plans hk
  let j := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
  let rows := plans[i].shape.rows
  let cols := plans[i].shape.columns
  let R := MBQCOriginalRosterRest plans S k i
  let _ : Fintype R := Fintype.ofFinite _
  let E := mbqcOriginalRosterEdgeBefore plans S hk
  let F := mbqcOriginalRosterEdgeAfter plans S hk
  let aux := liveReference (cvqcPrivate3_Idle plans k i) Ω
  let A := mbqcOriginalCopyAngles rows cols j 1 (a,())
  let angle := mbqcOriginalCopyAngleAt rows cols A
  let U := mbqcOriginalCopyPlacedUndo rows cols R angle (fun _ => 0) j
  let D := mbqcOriginalCopyReferenceLayout rows cols R j
  have hOut : (liveReference (cvqcPrivate3_Live plans (k+1)) Ω).submatrix F.symm F.symm =
      liveReference (cvqcPrivate3_Copy plans i (j+1)) aux := by
    have h := mbqcLiveReference_regroup (cvqcPrivate3_afterLive plans hk) Ω
    change (liveReference (cvqcPrivate3_Copy plans i (j+1)) aux).submatrix _ _ = _ at h
    rw [← cvqcPrivate3_afterChart plans S hk] at h
    change (liveReference (cvqcPrivate3_Copy plans i (j+1)) aux).submatrix F F = _ at h
    rw [← h]
    ext p q
    simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]
  have hIn : (liveReference (cvqcPrivate3_Copy plans i j) aux).submatrix E E = liveReference (cvqcPrivate3_Live plans k) Ω := by
    change (liveReference (cvqcPrivate3_Copy plans i j) aux).submatrix (mbqcOriginalRosterEdgeBefore plans S hk)
      (mbqcOriginalRosterEdgeBefore plans S hk) = _
    rw [cvqcPrivate3_beforeChart plans S hk]
    exact mbqcLiveReference_regroup (cvqcPrivate3_beforeLive plans hk) Ω
  have hPrior : D.prior (liveReference (cvqcPrivate3_Copy plans i (j+1)) aux) = liveReference (cvqcPrivate3_Copy plans i j) aux :=
    mbqcOriginalCopyReferenceLayout_prior_live (mbqcOriginalEdgeCopy_at plans hk) aux
  have hUndo : U * liveReference (cvqcPrivate3_Copy plans i j) aux * Uᴴ = liveReference (cvqcPrivate3_Copy plans i j) aux :=
    mbqcOriginalCopyPlacedUndo_live (mbqcOriginalEdgeCopy_at plans hk) angle (fun _ => 0) aux
  change (U * D.prior ((liveReference (cvqcPrivate3_Live plans (k+1)) Ω).submatrix F.symm F.symm) * Uᴴ).submatrix E E = _
  rw [hOut,hPrior,hUndo,hIn]

/-- The complete original raw reply and Pauli word at the active graph
cut preserve the incoming maximally mixed live reference while retaining
every idle, retired, and originally external coordinate. -/
theorem mbqcOriginalRosterCuts_coherentReference_live {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (a : (mbqcOriginalRosterCuts plans S cap mode step k).Angle)
    (u : MBQCOriginalRosterCoherentSide n plans S k)
    (d : NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step k).width)
    (b : Bool) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits (step k).outW.length,
      ∑ q : NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step k).width ×
          NativeMeasuredWord (mbqcOriginalRosterCuts plans S cap mode step k).width,
        refMass (liveReference (cvqcPrivate3_Live plans (k+1)) Ω)
          ((mbqcOriginalRosterCuts_coherentLaw (S := S) plans hk cap mode step raw).nextSide a u q d b).cipher) =
      refMass (liveReference (cvqcPrivate3_Live plans k) Ω) u.cipher := by
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hCut : D = C := by unfold D C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let laws (raw : Qubits (step k).outW.length) : C.CoherentLaw raw := ⟨
    mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw,
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) raw⟩
  let W (Q : MBQCOriginalRosterCut plans S k (step k)) := NativeMeasuredWord Q.width
  let prior := liveReference (cvqcPrivate3_Live plans k) Ω
  let after := liveReference (cvqcPrivate3_Live plans (k+1)) Ω
  have hConst (X : MBQCOriginalRosterCut plans S k (step k)) (he : X = C) (a₀ : X.Angle) (d₀ : W X) :
      (∑ raw : Qubits (step k).outW.length, ∑ q : W X × W X,
        refMass after ((he.symm ▸ laws raw : X.CoherentLaw raw).nextSide a₀ u q d₀ b).cipher) =
      refMass prior u.cipher := by
    subst X
    change (∑ raw : Qubits (step k).outW.length, ∑ q : W C × W C,
      refMass after (mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) raw a₀ u q d₀ b).cipher) = _
    rw [mbqcOriginalRosterCutAt_coherentReference_eq plans hk cap mode (step k) a₀ u d₀ b after]
    exact congrArg (fun M => refMass M u.cipher)
      (mbqcOriginalRosterCutAt_coherentReference_live plans hk cap mode (step k) a₀ Ω)
  exact hConst D hCut a d

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalUniformHistory


set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 13000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate4_Word (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)
private abbrev cvqcPrivate4_Live (plans : List MBQCCopyPlan) (k : ℕ) := ∀ j, MBQCOriginalRosterCopyWords plans k j

/-- A fixed family of references is exactly preserved by the sum over
all the original raw and Pauli refinements of the complete graph. -/
theorem mbqcOriginalCoherentCipherHistory_reference {A X : ℕ → Type*} {R : ℕ → Type}
    [∀ j, Fintype (A j)] [∀ j, Fintype (R j)] {Out : Type*} [Fintype Out]
    (m : ℕ → ℕ) (cipher : ∀ j, X j → Matrix Out (A j) ℂ)
    (next : ∀ j, X j → R j → cvqcPrivate4_Word m j × cvqcPrivate4_Word m j → Bool → X (j+1))
    (Ω : ∀ j, Matrix (A j) (A j) ℂ) (k h : ℕ)
    (hNext : ∀ j, k ≤ j → j < k+h → ∀ u b,
      (∑ raw : R j, ∑ q : cvqcPrivate4_Word m j × cvqcPrivate4_Word m j, refMass (Ω (j+1)) (cipher (j+1) (next j u raw q b))) =
        refMass (Ω j) (cipher j u))
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : X k) :
    (∑ p : mbqcOriginalCoherentCipherHistory R m k h,
      refMass (Ω (physicalReadPathEnd k h)) (cipher _ (p.run m next k h b u))) = refMass (Ω k) (cipher k u) := by
  induction h generalizing k with
  | zero =>
    change (∑ _ : Unit, refMass (Ω k) (cipher k u)) = _
    exact Fintype.sum_unique _
  | succ h ih =>
    obtain ⟨b,bs⟩ := b
    let Q := cvqcPrivate4_Word m k × cvqcPrivate4_Word m k
    let Tail := mbqcOriginalCoherentCipherHistory R m (k+1) h
    let eval (front : R k × Q) (tail : Tail) := refMass (Ω (physicalReadPathEnd (k+1) h))
      (cipher _ (tail.run m next (k+1) h bs (next k u front.1 front.2 b)))
    change (∑ p : (R k × Q) × Tail, eval p.1 p.2) = _
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    calc
      _ = ∑ raw : R k, ∑ q : Q, refMass (Ω (k+1)) (cipher (k+1) (next k u raw q b)) := by
        apply Finset.sum_congr rfl
        intro raw _
        apply Finset.sum_congr rfl
        intro q _
        exact ih (k+1) (fun j hj hJ => hNext j (by omega) (by omega)) bs (next k u raw q b)
      _ = _ := hNext k le_rfl (by omega) u b

/-- At every fixed public angle tape and Fourier choice, all complete
original physical graph refinements preserve the exact incoming
maximally mixed live reference and its unchanged external density. -/
theorem mbqcOriginalRosterCoherentCipherHistory_uniformReference {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (decoded : ∀ j, cvqcPrivate4_Word (fun r => (mbqcOriginalRosterCuts plans S cap mode step r).width) j)
    (k h : ℕ) (hk : k+h ≤ mbqcPlanEdgeRounds plans) (Ω : Matrix S S ℂ)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h)
    (u : MBQCOriginalRosterCoherentSide n plans S k) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m (j : ℕ) := (D j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let advance (j : ℕ) (w : MBQCOriginalRosterCoherentSide n plans S j)
        (raw : R j) (q : cvqcPrivate4_Word m j × cvqcPrivate4_Word m j) (c : Bool) :=
      if hj : j < mbqcPlanEdgeRounds plans then
        (mbqcOriginalRosterCuts_coherentLaw (S := S) plans hj cap mode step raw).nextSide (angle j) w q (decoded j) c
      else ⟨0,0,fun _ _ => 0⟩
    (∑ p : mbqcOriginalCoherentCipherHistory R m k h,
      refMass (liveReference (cvqcPrivate4_Live plans (physicalReadPathEnd k h)) Ω) (p.run m advance k h b u).cipher) =
      refMass (liveReference (cvqcPrivate4_Live plans k) Ω) u.cipher := by
  intro D m R advance
  refine mbqcOriginalCoherentCipherHistory_reference
    (A := MBQCOriginalRosterBasis plans S) (X := fun j => MBQCOriginalRosterCoherentSide n plans S j)
    (R := R) (Out := Qubits n) m (fun _ w => w.cipher) advance (fun j => liveReference (cvqcPrivate4_Live plans j) Ω) k h ?_ b u
  intro j _ hj w c
  have ht : j < mbqcPlanEdgeRounds plans := hj.trans_le hk
  simp only [advance,dif_pos ht]
  exact mbqcOriginalRosterCuts_coherentReference_live plans ht cap mode step (angle j) w (decoded j) c Ω

end

end QSampVerif

end


