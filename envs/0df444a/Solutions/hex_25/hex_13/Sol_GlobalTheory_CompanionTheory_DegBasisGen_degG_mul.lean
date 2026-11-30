-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBasisGen.degG_mul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:28:46.101534+00:00
-- url     : https://prove2.me/submissions/93c77c25-07ef-431f-9fb3-8e08e9dc7a14

import Definitions.hex_1f.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBasisGeneral
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBasisGen

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem aux_sub {κ κ' : Type} (e : κ' ≃ κ) (x : GA E n) (M : Matrix (Fin n) κ E) :
    ((x⁻¹ : GA E n).val * (M.submatrix id e).map (algebraMap E (Ad E)))
      = ((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))).submatrix id e := rfl

theorem aux_smul {κ : Type} [Fintype κ] [DecidableEq κ] {R : Type} [CommRing R] (f : Ad E →+* R) (x : GA E n)
    (P : Matrix (Fin n) κ E) (s : Matrix κ κ E) :
    (((x⁻¹ : GA E n).val * (P * s).map (algebraMap E (Ad E))).map f)
      = (((x⁻¹ : GA E n).val * P.map (algebraMap E (Ad E))).map f) * ((s.map (algebraMap E (Ad E))).map f) := by
  have e : (x⁻¹ : GA E n).val * (P * s).map (algebraMap E (Ad E))
      = ((x⁻¹ : GA E n).val * P.map (algebraMap E (Ad E))) * s.map (algebraMap E (Ad E)) := by
    rw [Matrix.map_mul, Matrix.mul_assoc]
  rw [e]
  exact Matrix.map_mul

theorem aux_det {κ : Type} [Fintype κ] [DecidableEq κ] {R : Type} [CommRing R] (f : Ad E →+* R) (s : Matrix κ κ E) :
    ((s.map (algebraMap E (Ad E))).map f).det = f (algebraMap E (Ad E) s.det) := by
  rw [RingHom.map_det, RingHom.map_det]
  rfl
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBasisGen
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem _root_.solution (mF : MulF) (mI : MulI) (lg : LogAbsBasic) (fs : FinSupp) {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : GA E n) (P : Matrix (Fin n) κ E) (hP : LinearIndependent E Pᵀ) (s : Matrix κ κ E) (hs : s.det ≠ 0) :
    degG x (P * s) = degG x P  := by
  have hu : ∀ w : HeightOneSpectrum (𝓞 E), IsUltrametricDist (w.adicCompletion E) := aux_ultra
  obtain ⟨L, hL⟩ : ∃ L : Matrix κ (Fin n) E, L * P = 1 := by
    have hinj : Function.Injective (Matrix.toLin' P) := by
      have : Function.Injective P.mulVec := Matrix.mulVec_injective_iff.mpr hP
      exact this
    obtain ⟨g, hg⟩ := (Matrix.toLin' P).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
    refine ⟨LinearMap.toMatrix' g, ?_⟩
    have := congrArg LinearMap.toMatrix' hg
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
  set A : Matrix (Fin n) κ (Ad E) := (x⁻¹ : GA E n).val * P.map (algebraMap E (Ad E)) with hAdef
  have hY : (L.map (algebraMap E (Ad E)) * x.val) * A = 1 := by
    rw [hAdef, Matrix.mul_assoc, ← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul, ← Matrix.map_mul, hL]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨nzI, nzF, fin⟩ := fs E (Fin n) κ A _ hY
  have hdu : IsUnit (algebraMap E (Ad E) s.det) := (isUnit_iff_ne_zero.mpr hs).map _
  have fin2 := (lg E).1 _ hdu
  have h0 : logAbs (algebraMap E (Ad E) s.det) = 0 := (lg E).2.2 _ hs
  have nzv : ∀ v : InfinitePlace E, ‖cV v (algebraMap E (Ad E) s.det)‖ ≠ 0 := fun v =>
    norm_ne_zero_iff.mpr (hdu.map (cV v)).ne_zero
  have nzw : ∀ w : HeightOneSpectrum (𝓞 E), ‖cW w (algebraMap E (Ad E) s.det)‖ ≠ 0 := fun w =>
    norm_ne_zero_iff.mpr (hdu.map (cW w)).ne_zero
  have eI : ∀ v, Real.log (nI (((x⁻¹ : GA E n).val * (P * s).map (algebraMap E (Ad E))).map (cV v)))
      = Real.log (nI (A.map (cV v))) + Real.log (‖cV v (algebraMap E (Ad E) s.det)‖ ^ 2) := by
    intro v
    rw [aux_smul, (mI (Fin n) (Fin n) κ _).2.1, aux_det, Real.log_mul (nzI v) (pow_ne_zero _ (nzv v))]
  have eF : ∀ w : HeightOneSpectrum (𝓞 E), Real.log (nF (((x⁻¹ : GA E n).val * (P * s).map (algebraMap E (Ad E))).map (cW w)))
      = Real.log (nF (A.map (cW w))) + Real.log ‖cW w (algebraMap E (Ad E) s.det)‖ := by
    intro w
    haveI := hu w
    rw [aux_smul, (mF (w.adicCompletion E) (Fin n) (Fin n) κ _).2.1, aux_det, Real.log_mul (nzF w) (nzw w)]
  have f1 : (Function.support fun w : HeightOneSpectrum (𝓞 E) => Real.log (nF (A.map (cW w)))).Finite := by
    refine fin.subset fun w hw => ?_
    intro h
    exact hw (by show Real.log (nF (A.map (cW w))) = 0; rw [h, Real.log_one])
  unfold PositivityTheory.Rg.BcB.D1.degG
  rw [Finset.sum_congr rfl (fun v _ => eI v), finsum_congr eF, Finset.sum_add_distrib, finsum_add_distrib f1 fin2]
  unfold PositivityTheory.Rg.BcB.logAbs at h0
  rw [← hAdef]
  linarith

