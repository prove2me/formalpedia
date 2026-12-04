-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.WeylCompactTorusIdentity.neg_one_pow_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:00:57.30958+00:00
-- url     : https://prove2.me/submissions/598d3204-d922-46de-a886-34b2ccbbefb1

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_2c.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VdmSplit
import Definitions.hex_1e.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSplitsCompactNoncompact
import Definitions.hex_e5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointDetOnCompactTorus
import Definitions.hex_77.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumShiftHolds
import Definitions.hex_cf.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylFormulaCompactTorusIdentityOfIngredients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PsCo.PcEG
noncomputable section
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
open GlobalTheory.HCChar (dsChar)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
open GlobalTheory.PsCo.PcEF.WeylCompactTorusIdentity
theorem solution (k : ℕ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
