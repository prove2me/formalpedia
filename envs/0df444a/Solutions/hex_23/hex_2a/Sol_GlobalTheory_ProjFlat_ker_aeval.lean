-- Prove2me | solution 1 for GlobalTheory.ProjFlat.ker_aeval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:35:47.971575+00:00
-- url     : https://prove2.me/submissions/ec45e130-8ee1-4e75-bdc2-0ecd0a80bedd

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_76.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsProjCoordRepresentationHomogeneousIdealFla
import Theorems.hex_bc.hex_ef.Thm_GlobalTheory_ProjFlat_map_eq_zero_of_forms
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ProjFlat
open MvPolynomial TopologicalSpace GlobalTheory.ProjSpace GlobalTheory.ProjQuot GlobalTheory.QCoh.Qcqs
variable {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] {r : σ → A} {i : σ}
  {I : Ideal (MvPolynomial σ R)}
namespace GlobalTheory.ProjFlat
theorem _root_.solution (hi : r i = 1) (hI : ∀ F ∈ I, ∀ e, homogeneousComponent e F ∈ I)
    (H : ∀ t (F : MvPolynomial σ R), F.IsHomogeneous t → (aeval r F = 0 ↔ ∃ k, X i ^ k * F ∈ I)) :
    RingHom.ker (aeval (R := R) r) = I ⊔ Ideal.span {X i - 1} := by
  have h1 : Ideal.span {X i - 1} ≤ RingHom.ker (aeval (R := R) r) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, aeval_X, hi, map_one, sub_self]
  refine le_antisymm (fun p hp => ?_) (sup_le (fun F hF => ?_) h1)
  · let K : Ideal (MvPolynomial σ R) := Ideal.span {X i - 1}
    have hq : Ideal.Quotient.mkₐ R K (X i) = 1 :=
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
    obtain ⟨n, G, hG, e⟩ := exists_isHomogeneous_aeval_eq
      (r := fun j => Ideal.Quotient.mkₐ R K (X j)) (i := i) hq p
    have e0 : aeval (fun j => Ideal.Quotient.mkₐ R K (X j)) = Ideal.Quotient.mkₐ R K :=
      algHom_ext fun j => aeval_X _ _
    rw [e0] at e
    have e1 : G - p ∈ K := Ideal.Quotient.eq.1 e
    have e2 : aeval r G = 0 := by
      have := (RingHom.ker (aeval (R := R) r)).add_mem (h1 e1) hp
      rwa [sub_add_cancel] at this
    obtain ⟨k, hk⟩ := (H n G hG).1 e2
    have e3 : (X i ^ k - 1) * G ∈ K := K.mul_mem_right _ (Ideal.mem_span_singleton.2 (by
      simpa using sub_dvd_pow_sub_pow (X i : MvPolynomial σ R) 1 k))
    have e4 : p = X i ^ k * G + -((X i ^ k - 1) * G + (G - p)) := by ring
    rw [e4]
    exact Submodule.add_mem_sup hk (K.neg_mem (K.add_mem e3 e1))
  · exact map_eq_zero_of_forms (RingHomClass.toRingHom (aeval (R := R) r)) hI
      (fun t G hG jG => (H t G hG).2 ⟨0, by rwa [pow_zero, _root_.one_mul]⟩) hF
end GlobalTheory.ProjFlat
