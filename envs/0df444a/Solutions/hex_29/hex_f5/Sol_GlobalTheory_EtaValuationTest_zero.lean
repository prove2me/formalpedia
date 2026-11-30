-- Prove2me | solution 1 for GlobalTheory.EtaValuationTest.zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:09:28.258197+00:00
-- url     : https://prove2.me/submissions/0311590d-93ce-4254-bc1c-2a5637cf96f5

import Mathlib
import Definitions.hex_da.hex_24.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ETExSt
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_EtValLink
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_4e.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FormAtOfClause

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
open GlobalTheory GlobalTheory.EtaValuationTest
open Formalism.MainNotions Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.ModuliIntegralCharts.H1
variable {D : Formalism.BasicNotions.D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace GlobalTheory.EtaValuationTest
theorem _root_.solution (X : WeightAlgebra.PJ D B P j) (i : ℕ) : EtVal X i 0 := by
  intro la y
  rw [map_zero, X.vAt_zero]; exact le_top
end GlobalTheory.EtaValuationTest
