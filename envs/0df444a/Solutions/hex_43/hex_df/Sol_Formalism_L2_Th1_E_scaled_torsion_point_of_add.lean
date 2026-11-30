-- Prove2me | solution 1 for Formalism.L2.Th1.E.scaled_torsion_point_of_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:50:53.619612+00:00
-- url     : https://prove2.me/submissions/c56144a3-0722-4f4e-bd8a-ccab7e1c5371

import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_fb.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_CmIntegralityOfTorsionPoints
import Definitions.hex_97.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_Taylor0ConstMul
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_67.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ScaledTorsionPointNonsingular
import Theorems.hex_8e.hex_ec.Thm_Formalism_L2_Th1_E_ScaledTorsionTransport_transport
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_46.Thm_Formalism_L2_Th1_E_AnaSys_ptOf_notMem
import Theorems.hex_58.hex_be.Thm_Formalism_L2_Th1_E_PtOfZero_of
import Theorems.hex_96.hex_05.Thm_Formalism_L2_Th1_E_ScaledModelNorms_dwp_scale
import Theorems.hex_1c.hex_61.Thm_Formalism_L2_Th1_E_ScaledModelNorms_ptOf_notMem
import Theorems.hex_7d.hex_ca.Thm_Formalism_L2_Th1_E_Tor_nsmul_ptOf
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1
open Classical
namespace Formalism.L2.Th1.E
theorem _root_.solution (hA : PtOfAdd) : ScaledTorsionPointNonsingular := by
  intro l _ L ι lam hlam z N hNz hz
  have hμ0 : ι.symm lam ≠ 0 := by
    intro h0
    apply hlam
    rw [← ι.apply_symm_apply lam, h0, map_zero]
  have hc : (ι.symm lam)⁻¹ ≠ 0 := inv_ne_zero hμ0
  obtain ⟨hmem, -, -, hwp, -, -, -, -, -, hg2, hg3⟩ := F.homogeneity L _ hc
  have hz' : (ι.symm lam)⁻¹ * z ∉ (F.scalePair L _ hc).lattice := by
    rw [hmem, inv_mul_cancel_left₀ hc]
    exact hz
  have hNz' : (N : ℂ) * ((ι.symm lam)⁻¹ * z) ∈ (F.scalePair L _ hc).lattice := by
    rw [hmem]
    have e : ((ι.symm lam)⁻¹)⁻¹ * ((N : ℂ) * ((ι.symm lam)⁻¹ * z)) = (N : ℂ) * z := by
      field_simp
    rw [e]
    exact hNz
  have htor := Tor.nsmul_ptOf (l := l) (L := F.scalePair L _ hc) (ι := ι) hA PtOfZero_of
    ((ι.symm lam)⁻¹ * z) N
  rw [(PtOfZero_of l (F.scalePair L _ hc) ι _).2 hNz',
    AnaSys.ptOf_notMem (l := l) (L := F.scalePair L _ hc) (ι := ι) _ hz'] at htor
  refine ScaledTorsionTransport.transport ?_ ?_ ?_ _ N htor
  · simp only [curveL, hg2, hg3, map_mul, map_inv₀, map_pow, inv_pow, inv_inv,
      RingEquiv.apply_symm_apply]
  · simp only [hwp, map_mul, map_inv₀, map_pow, inv_pow, inv_inv, RingEquiv.apply_symm_apply]
  · simp only [ScaledModelNorms.dwp_scale, map_mul, map_inv₀, map_pow, inv_pow, inv_inv,
      RingEquiv.apply_symm_apply]
end Formalism.L2.Th1.E
