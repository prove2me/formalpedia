-- Prove2me | solution 1 for Formalism.L2.Th1.G.IntDThmBGauss_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:01.958818+00:00
-- url     : https://prove2.me/submissions/09acd049-2a5c-422c-a2ef-edfb24f4012c

import Definitions.hex_e4.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_IntDThmBGauss
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel
import Definitions.hex_36.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_IntDBG
import Theorems.hex_0f.hex_78.Thm_Formalism_DworkPowerSeriesWeights_thmBGauss
import Theorems.hex_5b.hex_39.Thm_Formalism_L2_Th1_G_TwoKernelNormBounds_constantCoeff_betaPair
import Theorems.hex_74.hex_02.Thm_Formalism_L2_Th1_G_TwoKernelNormBounds_norm_mul_le_one_of_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
open Formalism.L2.Th1.C
namespace Formalism.L2.Th1.G
theorem _root_.solution (hI : IntAtD) (hC : ShapeCong) : IntDThmBGauss := by
  intro p _ l linv ph hF hu h1 hSh h2 O _ _ τ hE hB hN hA n m _ _ _ w hw δ hδ Th G hG hT
    H _ _ N0 N1 A u th Q2 hAx hth hu1 hQ0 hQ hlin TT colN ht hht hht1 I nu1 nu2 size e1 e2 e3 nn
  have hp0 : ((p : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨J, hJ, hJe⟩ := hI ℂ_[p] l linv ph p hF hu h1 hSh O τ hE hB hN hA n m w hw δ hδ Th G hG hT
  obtain ⟨sg, hsg, hsge⟩ := hC ℂ_[p] n _ (jet l ph 2) th (fun j => τ (w j)) A (betaPair H N0 N1 u) Q2 h2
    (TwoKernelNormBounds.norm_mul_le_one_of_half _ _ _ (norm_pos_iff.mpr hp0) hSh.1 hth) hAx
    (TwoKernelNormBounds.constantCoeff_betaPair H N0 N1 u) hQ0 hQ hlin J hJ
  rw [hJe, hsge]
  exact Formalism.DworkPowerSeriesWeights.thmBGauss p H N0 N1 (jet l ph 2) u hSh.1 hu1 sg hsg TT colN ht hht hht1 I nu1 nu2
    size e1 e2 e3 nn
end Formalism.L2.Th1.G
