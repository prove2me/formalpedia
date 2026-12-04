-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DefiniteForm.stDefinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:36:47.3905+00:00
-- url     : https://prove2.me/submissions/e35d0b32-d31f-49e0-8df3-ca2ea643d14c

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalUnitaryGroupIsoConjIsometry
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Definitions.hex_b8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfValuedSubOneLt
import Definitions.hex_a9.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DefinitenessStatement
import Theorems.hex_f3.hex_01.Thm_GlobalTheory_CompanionTheory_DefiniteForm_exists_large_sq
import Theorems.hex_7c.hex_bd.Thm_GlobalTheory_CompanionTheory_DefiniteForm_isHermND_diagonal
import Theorems.hex_96.hex_f1.Thm_GlobalTheory_CompanionTheory_DefiniteForm_isPosDef_diagonal
import Theorems.hex_68.hex_51.Thm_GlobalTheory_CompanionTheory_DefiniteForm_locIso
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7d.hex_22.Thm_GlobalTheory_CMConjInvol_cm_conj_invol_fixed
import Theorems.hex_e5.hex_da.Thm_GlobalTheory_HermDiag_exists_congr_diagonal
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DefiniteForm
open CompanionTheory.Rg.Fl
namespace GlobalTheory.CompanionTheory.DefiniteForm
theorem _root_.solution : StDefinite := by
  intro F E _ _ _ _ _ σ hc n J hJ v
  obtain ⟨hinv, hfix⟩ := GlobalTheory.CMConjInvol.cm_conj_invol_fixed F E σ hc
  obtain ⟨P, d, hP, hPd, hdf, hd0⟩ := GlobalTheory.HermDiag.exists_congr_diagonal (c := (σ : E →+* E)) (G := J) two_ne_zero
    (fun t => hinv t) (fun a b => hJ.1 b a)
  choose a ha using fun i => hfix (d i) (hdf i)
  have had : d = fun i => algebraMap F E (a i) := funext fun i => (ha i).symm
  have ha0 : ∀ i, a i ≠ 0 := fun i h => hd0 hJ.2 i (by rw [← ha i, h, map_zero])
  obtain ⟨N, hN, hsq⟩ := exists_large_sq v a ha0 (∑ i, ∑ τ : E →+* ℂ, |(τ (d i)).re|)
  have hpos : ∀ (τ : E →+* ℂ) i, 0 < (τ (algebraMap F E (a i + N))).re := by
    intro τ i
    have hle : |(τ (d i)).re| ≤ ∑ i, ∑ τ : E →+* ℂ, |(τ (d i)).re| :=
      (Finset.single_le_sum (f := fun τ : E →+* ℂ => |(τ (d i)).re|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ τ)).trans
      (Finset.single_le_sum (f := fun i => ∑ τ : E →+* ℂ, |(τ (d i)).re|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    have h3 := neg_abs_le (τ (d i)).re
    rw [map_add, map_add, ha i, map_natCast, map_natCast, Complex.add_re, Complex.natCast_re]
    linarith
  have he0 : ∀ i, a i + N ≠ 0 := by
    intro i h
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    have := hpos τ i
    rw [h, map_zero, map_zero, Complex.zero_re] at this
    exact lt_irrefl _ this
  choose c hc' using hsq
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have := hc' i
    rw [h, zero_mul, zero_mul] at this
    exact (map_ne_zero _).2 (he0 i) this.symm
  refine ⟨diagonal fun i => algebraMap F E (a i + N), isHermND_diagonal σ _ he0,
    isPosDef_diagonal σ hc.2.2.2 _ hpos, ?_⟩
  rw [had] at hPd
  exact locIso σ hinv J P hP a _ hPd v c hc0 hc'
end GlobalTheory.CompanionTheory.DefiniteForm
