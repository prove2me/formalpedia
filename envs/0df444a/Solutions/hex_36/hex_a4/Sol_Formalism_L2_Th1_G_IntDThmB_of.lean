-- Prove2me | solution 1 for Formalism.L2.Th1.G.IntDThmB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:56:16.246719+00:00
-- url     : https://prove2.me/submissions/9393825e-9a4b-4bdf-b126-66159cea7f13

import Definitions.hex_9a.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_IntDThmB
import Definitions.hex_d3.hex_61.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Kernel
import Definitions.hex_98.hex_71.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_IntDThmBOf
import Theorems.hex_d3.hex_d6.Thm_Formalism_DworkPowerSeriesWeights_thmB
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
theorem _root_.solution (hI : IntAtD) (hC : ShapeCong) : IntDThmB := by
  intro K _ _ _ l linv ph d hF hu h1 hSh hd0 hd1 h2 O _ _ τ hE hB hN hA n m _ _ _ w hw δ hδ Th G hG hT
    H _ _ N0 N1 A u th Q2 hAx hth hu1 hQ0 hQ hlin x hx hdet TT colN p hp hp1 I nu1 nu2 size e1 e2 e3
  obtain ⟨J, hJ, hJe⟩ := hI K l linv ph d hF hu h1 hSh O τ hE hB hN hA n m w hw δ hδ Th G hG hT
  obtain ⟨sg, hsg, hsge⟩ := hC K n _ (jet l ph 2) th (fun j => τ (w j)) A (betaPair H N0 N1 u) Q2 h2
    (TwoKernelNormBounds.norm_mul_le_one_of_half _ _ _ hd0 hSh.1 hth) hAx (TwoKernelNormBounds.constantCoeff_betaPair H N0 N1 u)
    hQ0 hQ hlin J hJ
  rw [hJe, hsge]
  exact Formalism.DworkPowerSeriesWeights.thmB K ‖(d : K)‖ hd0 hd1 H N0 N1 (jet l ph 2) u hSh.1 hu1 sg hsg x hx hdet TT colN p
    hp hp1 I nu1 nu2 size e1 e2 e3
end Formalism.L2.Th1.G
