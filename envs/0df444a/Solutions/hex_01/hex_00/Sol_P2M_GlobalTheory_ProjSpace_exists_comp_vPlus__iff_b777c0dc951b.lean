-- Prove2me | solution 1 for P2M_GlobalTheory_ProjSpace_exists_comp_vPlus__iff_b777c0dc951b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:59:33.24935+00:00
-- url     : https://prove2.me/submissions/9ab1d470-b3f4-4dbb-a13e-79bde26fdb8d

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_c7.hex_c0.Thm_GlobalTheory_ProjSpace_exists_lift_of_cover
import Theorems.hex_2f.hex_58.Thm_P2M_GlobalTheory_ProjSpace_vPlus__app_formOn_eq_zero_iff_ec049f05a678
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_b1.hex_8b.Thm_GlobalTheory_ProjFrac_awayToSection_mk
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (φ : Y ⟶ PSpace R N) :
    (∃ ψ : Y ⟶ VPlus I, ψ ≫ vPlusι I = φ) ↔ ∀ (i : Fin (N + 1)) (n : ℕ) (f : MvPolynomial (Fin (N + 1)) R)
      (hf : f.IsHomogeneous n), f ∈ I → (φ.app (chart R N i)).hom (formOn (chart R N i) i le_rfl n f hf) = 0 := by
  constructor
  · rintro ⟨ψ, rfl⟩ i n f hf hI
    exact (congrArg (ψ.app _).hom ((vPlusι_app_formOn_eq_zero_iff I i hf).2 ⟨0, by simpa using hI⟩)).trans
      (map_zero _)
  · intro H
    refine exists_lift_of_cover _ φ _ (isAffineOpen_chart R N) (iSup_chart R N) fun i s hs => ?_
    obtain ⟨x, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      (Proj.basicOpenIsoAway (grading R N) (X i) (X_mem R N i) one_pos).hom).2 s
    obtain ⟨n, f, hf, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _ (X_mem R N i) x
    have hf' : f.IsHomogeneous n := by simpa using hf
    have e : (Proj.awayToSection (grading R N) (X i)).hom
        (HomogeneousLocalization.Away.mk _ (X_mem R N i) n f hf) = formOn (chart R N i) i le_rfl n f hf' := by
      rw [awayToSection_mk]
      exact frac_eq rfl
    obtain ⟨m, hm⟩ := (vPlusι_app_formOn_eq_zero_iff I i hf').1 ((congrArg _ e).symm.trans hs)
    refine (congrArg _ (e.trans ?_)).trans (H i (m + n) _ ((isHomogeneous_X_pow i m).mul hf') hm)
    exact frac_eq (by ring)
end GlobalTheory.ProjSpace
