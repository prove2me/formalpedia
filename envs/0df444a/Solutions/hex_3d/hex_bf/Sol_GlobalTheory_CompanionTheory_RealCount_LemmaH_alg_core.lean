-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.LemmaH.alg_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:02:44.057869+00:00
-- url     : https://prove2.me/submissions/79675e5f-c8f7-4c5d-a344-43684b13ad0e

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH
namespace GlobalTheory.CompanionTheory.RealCount.LemmaH
theorem _root_.solution (R U c0 Pa SA SB Ls L1 L2 G1 GA : ℝ) (hR : 0 < R) (hU : 0 < U)
    (h1 : SA ≤ R * c0) (h2 : U * (c0 - (R + U - 1)) ≤ SB) (h3 : Pa + SA + SB ≤ Ls + L1 + L2)
    (h4 : Pa ≤ Ls) (hE : GA ≤ G1 + R * U) (hC : R * L2 + 2 * R * U * (R + U) ≤ U * L1) :
    Pa + SA + GA ≤ Ls + L1 + G1 := by
  have hN : 0 < R + U := add_pos hR hU
  have a1 := mul_le_mul_of_nonneg_left h4 hU.le
  have a2 := mul_le_mul_of_nonneg_left h3 hR.le
  have a3 := mul_le_mul_of_nonneg_left h1 hU.le
  have a4 := mul_le_mul_of_nonneg_left h2 hR.le
  have a5 := mul_le_mul_of_nonneg_left hE hN.le
  have a6 := (mul_pos hR hU).le
  have key : (R + U) * (Pa + SA + GA) ≤ (R + U) * (Ls + L1 + G1) := by
    nlinarith [a1, a2, a3, a4, a5, a6, hC]
  exact le_of_mul_le_mul_left key hN
end GlobalTheory.CompanionTheory.RealCount.LemmaH
