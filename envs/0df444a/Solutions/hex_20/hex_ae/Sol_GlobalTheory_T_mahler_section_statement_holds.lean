-- Prove2me | solution 1 for GlobalTheory.T.mahler_section_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T05:11:57.834496+00:00
-- url     : https://prove2.me/submissions/273cb4e9-54f1-47e0-8d21-5600153e983f

import Mathlib
import Definitions.hex_8c.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHolds
import Mathlib
import Definitions.hex_de.hex_07.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsGroupHomog
import Definitions.hex_4e.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SectionInputs
import Definitions.hex_fb.hex_80.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IntStable
import Definitions.hex_59.hex_33.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_ValNeBot
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_eb.hex_78.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_DefiniteFormStabilizerFiniteAwayFromP
import Definitions.hex_fb.hex_80.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IntStable
import Definitions.hex_71.hex_44.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MahlerSectionStatementHoldsStatement
import Theorems.hex_53.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Short_mahlerSection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField Matrix ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Small GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.ArithBezout
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short ReciprocityTheory.ChartRestriction.G.T0
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GroundTheory.Heights₂.Heights.MahlerSection.Statement := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Short.mahlerSection | exact GlobalTheory.CompanionTheory.Ar.Short.mahlerSection | (intros; apply GlobalTheory.CompanionTheory.Ar.Short.mahlerSection <;> assumption)
end _root_.GlobalTheory.T
