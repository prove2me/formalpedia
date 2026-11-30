-- Prove2me | solution 1 for PositivityTheory.EqVol.eich_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:39.039236+00:00
-- url     : https://prove2.me/submissions/f9c5e1b8-4b9c-40da-a7c8-be9d01b5bd3e

import Definitions.hex_70.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_LocGen
import Definitions.hex_d7.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_EichAlongSub
import Definitions.hex_04.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_PHypPairExists
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a6.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_SA_eich_mulVec
import Theorems.hex_07.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_add_left
import Theorems.hex_93.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_add_right
import Theorems.hex_f3.hex_0d.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_smul_left
import Theorems.hex_d8.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_sub_left
import Theorems.hex_1d.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_SA_hf_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.conj_conj



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.SA
namespace PositivityTheory.EqVol
theorem _root_.solution {R : Type} [CommRing R] {N : ℕ} {σ : R →+* R} {J : Matrix (Fin N) (Fin N) R}
    (hσ : ∀ x, σ (σ x) = x) (hJ : Jᵀ = J.map σ) {e u u' : Fin N → R} (c c' : R) (he : hf σ J e e = 0)
    (hue : hf σ J u e = 0) (hue' : hf σ J u' e = 0) :
    eich σ J e u c * eich σ J e u' c' = eich σ J e (u + u') (c + c' - hf σ J u' u) := by
  have heu : hf σ J e u = 0 := by rw [← hf_symm hσ hJ, hue, map_zero]
  rw [ext_iff_mulVec]
  intro x
  rw [← mulVec_mulVec, eich_mulVec σ J e u, eich_mulVec σ J e u', eich_mulVec σ J e (u + u')]
  simp only [hf_add_left, hf_sub_left, hf_smul_left, hf_add_right, he, hue', heu, mul_zero, add_zero, sub_zero]
  module
end PositivityTheory.EqVol
