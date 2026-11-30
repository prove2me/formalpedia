-- Prove2me | solution 1 for GlobalTheory.ConvSer.norm_coeff_prod_X_sub_C_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:21:37.191995+00:00
-- url     : https://prove2.me/submissions/f1d896bb-23ba-48ee-bc74-e3306391f6bf

import Mathlib
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_71.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdXSubCNormLe
import Definitions.hex_77.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralCoeffInterpolationBivariateSeries
import Theorems.hex_6c.hex_23.Thm_GlobalTheory_RootProductCoeffBound_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer Polynomial
open GlobalTheory GlobalTheory.ConvSer
namespace GlobalTheory.ConvSer
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K]
    (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (S : Finset K) (hS : ∀ x ∈ S, ‖x‖ ≤ θ) (a : ℕ) :
    ‖(∏ x ∈ S, (X - C x) : K[X]).coeff a‖ ≤ θ ^ (S.card - a) := by
  first
  | exact @_root_.GlobalTheory.RootProductCoeffBound.main
  | exact _root_.GlobalTheory.RootProductCoeffBound.main
  | (apply _root_.GlobalTheory.RootProductCoeffBound.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.RootProductCoeffBound.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.RootProductCoeffBound.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.RootProductCoeffBound.main ..)
end GlobalTheory.ConvSer
