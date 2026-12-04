-- Prove2me | solution 1 for P2M_GlobalTheory_ProjSpace_vPlus__app_formOn_eq_zero_iff_ec049f05a678
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:48:46.884151+00:00
-- url     : https://prove2.me/submissions/e9d6edd6-828a-4d9d-b5df-70556b62360e

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_1b.hex_58.Thm_GlobalTheory_ProjSpace_quotHom_eq_zero_iff
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_b1.hex_8b.Thm_GlobalTheory_ProjFrac_awayToSection_mk
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))
namespace GlobalTheory.ProjSpace
theorem _root_.solution (i : Fin (N + 1)) {n : ℕ} {f : MvPolynomial (Fin (N + 1)) R}
    (hf : f.IsHomogeneous n) :
    ((vPlusι I).app (chart R N i)).hom (formOn (chart R N i) i le_rfl n f hf) = 0 ↔ ∃ m, X i ^ m * f ∈ I := by
  have hf' : f ∈ grading R N (n • 1) := by simpa using hf
  have e : formOn (chart R N i) i le_rfl n f hf = (Proj.awayToSection (grading R N) (X i)).hom
      (HomogeneousLocalization.Away.mk _ (X_mem R N i) n f hf') := by
    rw [awayToSection_mk]
    exact frac_eq rfl
  have e' := congrArg (fun ψ => ψ.hom (HomogeneousLocalization.Away.mk _ (X_mem R N i) n f hf'))
    (Proj.awayToSection_comp_appLE (quotHom I)
      (irrelevant_le_map_of_surjective _ Ideal.Quotient.mk_surjective) (X_mem R N i))
  have inj := (ConcreteCategory.bijective_of_isIso (Proj.basicOpenIsoAway _ (quotHom I (X i))
    ((quotHom I).2 (X_mem R N i)) one_pos).hom).1
  rw [e, Scheme.Hom.app_eq_appLE]
  refine (iff_of_eq (congrArg (· = 0) e')).trans ((map_eq_zero_iff _ inj).trans ?_)
  change HomogeneousLocalization.Away.map (quotHom I) (X i) _ = 0 ↔ _
  rw [HomogeneousLocalization.Away.map_mk, HomogeneousLocalization.ext_iff_val,
    HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨⟨_, m, rfl⟩, hm⟩
    exact ⟨m, (quotHom_eq_zero_iff I).1 (by simpa using hm)⟩
  · rintro ⟨m, hm⟩
    exact ⟨⟨_, m, rfl⟩, by simpa using (quotHom_eq_zero_iff I).2 hm⟩
end GlobalTheory.ProjSpace
