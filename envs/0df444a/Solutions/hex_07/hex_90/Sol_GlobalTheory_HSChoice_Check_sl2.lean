-- Prove2me | solution 1 for GlobalTheory.HSChoice.Check.sl2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:56:04.357551+00:00
-- url     : https://prove2.me/submissions/4c636b06-e2f9-4a03-aed4-648b2a9d639d

import Mathlib
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JoinCastSucc
import Theorems.hex_06.hex_4b.Thm_GlobalTheory_HSChoice_Check_shortLat_std

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights GlobalTheory.ChowHt GlobalTheory.Adelic
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.HSChoice
open GlobalTheory.HSChoice.Check
namespace GlobalTheory.HSChoice.Check
theorem _root_.solution : ShortLat (1 : Matrix (Fin 2) (Fin 2) ℚ) (fun _ => 1) 1 := shortLat_std 1
end GlobalTheory.HSChoice.Check
