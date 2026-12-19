-- Prove2me | solution 1 for UpperTheory.integrable_mul_conj_of_moderateGrowth_of_cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:25:52.876869+00:00
-- url     : https://prove2.me/submissions/6b7763f0-a738-4e7c-8d10-5694d29a9bef

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_2b.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_ContinuousLev
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_e1.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_RapidDecay
import Definitions.hex_5c.hex_03.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegrableMulConjOfModerateGrowthOfCuspidal
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_Phase_pair_int
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_1f.hex_8d.Thm_UpperTheory_ConvolutionTheory_BW_Pair_pair_int
import Theorems.hex_fb.hex_11.Thm_UpperTheory_ConvolutionTheory_BW_rapidDecay
import Theorems.hex_82.hex_52.Thm_UpperTheory_ConvolutionTheory_BW_umgOps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW
namespace UpperTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r : ℕ) (Φ ψ : Sm E r), 0 < r → Umg Φ → Umg ψ → Cusp ψ.1 →
          Integrable (fun y => onQ Φ.1 y * starRingEnd ℂ (onQ ψ.1 y)) (muQ E r) := by
  intro E _ _ _ r Φ ψ _ hΦ hψ hc
  obtain ⟨N, hN⟩ := hΦ.growth
  obtain ⟨B, hB⟩ := hN 1
  rw [map_one] at hB
  obtain ⟨C, hC⟩ := rapidDecay E r ψ hψ hc N
  exact Pair.pair_int hΦ.left hψ.left ((umgOps E r).2 Φ hΦ).1 ((umgOps E r).2 ψ hψ).1 (fun x => hB x) hC
end UpperTheory
