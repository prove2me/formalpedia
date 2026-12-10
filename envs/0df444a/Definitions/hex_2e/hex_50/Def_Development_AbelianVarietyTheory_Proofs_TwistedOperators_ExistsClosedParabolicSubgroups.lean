-- Prove2me | Definitions.hex_2e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClosedParabolicSubgroups
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsClosedParabolicSubgroups
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T01:06:00.636862+00:00
-- url     : https://prove2.me/theorems/2e50bbc9-17b5-563a-8966-d92cb870bfb5
-- title:
--   Exists Closed Parabolic Subgroups
-- statement:
--   Definitions and structural lemmas for Exists Closed Parabolic Subgroups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsClosedParabolicSubgroups.lean

import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_a7.hex_00.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
import Definitions.hex_4a.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedUnipotentRadicalAtRealPlaceTrivialAtPlacStatement
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalAtRealPlaceCommuteInfTrivialStatement
import Definitions.hex_4d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalEqAtRealPlaceMulTrivialAtPlaceStatement
import Definitions.hex_1c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelIndicatorTestFunctionFactorAtRealPlaceStatement
import Definitions.hex_c3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealComponentFrameHomUnitaryDiagStatement
import Definitions.hex_15.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClosedEmbeddingRealComponentUnipotentRadicalStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FibreAtTau
open GlobalTheory.FibreAtTau
variable {D : D7}
end GlobalTheory.FibreAtTau


