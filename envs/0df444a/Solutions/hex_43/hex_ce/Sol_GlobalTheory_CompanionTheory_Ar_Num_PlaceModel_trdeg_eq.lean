-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PlaceModel.trdeg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:25:18.867043+00:00
-- url     : https://prove2.me/submissions/d511ff3d-6090-4fd4-98d0-8d382efac581

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_59.hex_01.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsMultiProjPrimeExtTo
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_aa.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LocalizationModelOverPlace
import Theorems.hex_16.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Num_ZpModel_algebraMap_eq
import Theorems.hex_71.hex_88.Thm_GroundTheory_Arith_Iwasawa_IsDistinguished_mul
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω] {y : (Σ k, ι k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] [Algebra.IsAlgebraic ℤ O]
    {P : Ideal (MRing ι ℤ)} {Q : Ideal (MRing ι O)} (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hQP : Q.comap (MvPolynomial.map (Int.castRingHom O)) = P)
    (hCP : P.comap (C : ℤ →+* MRing ι ℤ) = ⊥) (hCQ : Q.comap (C : O →+* MRing ι O) = ⊥) :
    Algebra.trdeg O (MRing ι O ⧸ Q) = Algebra.trdeg ℤ (MRing ι ℤ ⧸ P) := by
  haveI := hP
  haveI := hQ
  let φ : (MRing ι ℤ ⧸ P) →+* (MRing ι O ⧸ Q) :=
    Ideal.quotientMap Q (MvPolynomial.map (Int.castRingHom O)) hQP.ge
  have hφ : Function.Injective φ := Ideal.quotientMap_injective' hQP.le
  let _ : Algebra (MRing ι ℤ ⧸ P) (MRing ι O ⧸ Q) := φ.toAlgebra
  have : @IsScalarTower ℤ (MRing ι ℤ ⧸ P) (MRing ι O ⧸ Q)
      Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : @IsScalarTower ℤ O (MRing ι O ⧸ Q) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)
  have : FaithfulSMul (MRing ι ℤ ⧸ P) (MRing ι O ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have hZ : Function.Injective (algebraMap ℤ (MRing ι ℤ ⧸ P)) := by
    refine (injective_iff_map_eq_zero (algebraMap ℤ (MRing ι ℤ ⧸ P))).2 fun a ha => ?_
    have h : (C a : MRing ι ℤ) ∈ P := Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using ha)
    have h' : a ∈ P.comap (C : ℤ →+* MRing ι ℤ) := h
    rw [hCP] at h'
    exact (Submodule.mem_bot _).1 h'
  have : @FaithfulSMul ℤ (MRing ι ℤ ⧸ P) Algebra.toSMul :=
    (faithfulSMul_iff_algebraMap_injective ℤ (MRing ι ℤ ⧸ P)).2 hZ
  have hOB : Function.Injective (algebraMap O (MRing ι O ⧸ Q)) := by
    refine (injective_iff_map_eq_zero (algebraMap O (MRing ι O ⧸ Q))).2 fun a ha => ?_
    have h : (C a : MRing ι O) ∈ Q :=
      Ideal.Quotient.eq_zero_iff_mem.1 (show Ideal.Quotient.mk Q (C a) = 0 from ha)
    have h' : a ∈ Q.comap (C : O →+* MRing ι O) := h
    rw [hCQ] at h'
    exact (Submodule.mem_bot _).1 h'
  have : FaithfulSMul O (MRing ι O ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hOB
  have hZO : Function.Injective (algebraMap ℤ O) := by
    refine (injective_iff_map_eq_zero (algebraMap ℤ O)).2 fun a ha => ?_
    have h : MvPolynomial.map (Int.castRingHom O) (C a : MRing ι ℤ) ∈ Q := by
      rw [map_C]
      have e : Int.castRingHom O a = 0 := by simpa using ha
      rw [e, map_zero]
      exact Q.zero_mem
    have h1 : (C a : MRing ι ℤ) ∈ P := by
      rw [← hQP]
      exact h
    have h' : a ∈ P.comap (C : ℤ →+* MRing ι ℤ) := h1
    rw [hCP] at h'
    exact (Submodule.mem_bot _).1 h'
  have : @FaithfulSMul ℤ O Algebra.toSMul := (faithfulSMul_iff_algebraMap_injective ℤ O).2 hZO
  have hφZ : Function.Injective (algebraMap ℤ (MRing ι O ⧸ Q)) := by
    rw [IsScalarTower.algebraMap_eq ℤ O (MRing ι O ⧸ Q)]
    exact hOB.comp hZO
  have : Algebra.IsAlgebraic (MRing ι ℤ ⧸ P) (MRing ι O ⧸ Q) := by
    refine ⟨fun b => ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction g using MvPolynomial.induction_on with
    | C a =>
      have h1 : IsAlgebraic ℤ (algebraMap O (MRing ι O ⧸ Q) a) :=
        (Algebra.IsAlgebraic.isAlgebraic a : IsAlgebraic ℤ a).algebraMap
      exact h1.extendScalars hZ
    | add f g hf hg =>
      rw [map_add]
      exact hf.add hg
    | mul_X f i hf =>
      rw [map_mul]
      refine hf.mul ?_
      have e : Ideal.Quotient.mk Q (X i) =
          algebraMap (MRing ι ℤ ⧸ P) (MRing ι O ⧸ Q) (Ideal.Quotient.mk P (X i)) := by
        change _ = φ _
        simp only [φ, Ideal.quotientMap_mk, map_X]
      rw [e]
      exact isAlgebraic_algebraMap _
  have h1 := trdeg_add_eq ℤ O (A := MRing ι O ⧸ Q)
  have h2 := trdeg_add_eq ℤ (MRing ι ℤ ⧸ P) (A := MRing ι O ⧸ Q)
  rw [trdeg_eq_zero (R := ℤ) (A := O), zero_add] at h1
  rw [trdeg_eq_zero (R := MRing ι ℤ ⧸ P) (A := MRing ι O ⧸ Q), add_zero] at h2
  exact h1.trans h2.symm
end GlobalTheory.CompanionTheory.Ar.Num.PlaceModel
