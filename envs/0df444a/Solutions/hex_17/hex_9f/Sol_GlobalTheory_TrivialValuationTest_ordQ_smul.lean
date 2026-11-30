-- Prove2me | solution 1 for GlobalTheory.TrivialValuationTest.ordQ_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:58:03.56179+00:00
-- url     : https://prove2.me/submissions/1fdea4c2-f08b-4ccf-aa8c-118612228c88

import Mathlib
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_b3.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_RegularityFirstClauseBot
import Theorems.hex_ad.hex_5c.Thm_GlobalTheory_TrivialValuationTest_vV_eq_zero_of_triv
import Theorems.hex_cc.hex_b7.Thm_Formalism_L2_Pj_evI_smul
import Theorems.hex_32.hex_a4.Thm_Formalism_L2_Pj_nval_mul_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TrivialValuationTest
open Formalism.L2.Pj Formalism.L2.PjFree NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.TrivialValuationTest
theorem _root_.solution (q : QPt Xo c) {a : c.F} (ha : a ≠ 0) (f : Rul Xo c) :
    ordQ Xo c q (a • f) = ordQ Xo c q f := by
  unfold ordQ
  rw [evI_smul]
  exact nval_mul_unit 1 ((map_ne_zero q.ι).2 ha) (vV_eq_zero_of_triv q.triv ha) _
end GlobalTheory.TrivialValuationTest
