-- Prove2me | solution 1 for GlobalTheory.KZ.Cmp.PrimChar.norm_pow_sub_pow_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T17:43:23.565039+00:00
-- url     : https://prove2.me/submissions/2b96884b-0634-4c10-8941-1afc894c59e9

import Mathlib
import Definitions.hex_5b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ChSumSubCMul
import Definitions.hex_0e.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSubOnePowThreeLe
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_79.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormPowSubPowLtOneOfUltra
import Definitions.hex_03.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPrimitiveCharacterTwist
import Theorems.hex_da.hex_4d.Thm_GlobalTheory_PowerDifferenceNorm_norm_pow_sub_pow_lt_one
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ PowerSeries GlobalTheory.KZ.Cmp
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.Cmp GlobalTheory.KZ.Cmp.PrimChar
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.KZ.Cmp.PrimChar
theorem _root_.solution {x y : Qbar l} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ < 1 :=
  _root_.GlobalTheory.PowerDifferenceNorm.norm_pow_sub_pow_lt_one hx hy h n
end GlobalTheory.KZ.Cmp.PrimChar
