-- Prove2me | solution 1 for GlobalTheory.PDA.PDPoly.augExp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:39:43.088837+00:00
-- url     : https://prove2.me/submissions/28dbf80e-61ab-4768-bce5-569074a09065

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_5d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersAugmentationIdeal
import Theorems.hex_6f.hex_4b.Thm_GlobalTheory_PDA_PDPoly_expTerm_zero
import Theorems.hex_31.hex_d2.Thm_GlobalTheory_PDA_PDPoly_expTerm_add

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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B]
open PowerSeries Finset
namespace GlobalTheory.PDA
namespace PDPoly
theorem _root_.solution (Q : PDPoly B) (p q : Q.P) : Q.augExp (p + q) = Q.augExp p * Q.augExp q := by
  rw [PDPoly.augExp, map_add, Finsupp.prod_add_index' Q.expTerm_zero Q.expTerm_add]; rfl
end PDPoly
end GlobalTheory.PDA
