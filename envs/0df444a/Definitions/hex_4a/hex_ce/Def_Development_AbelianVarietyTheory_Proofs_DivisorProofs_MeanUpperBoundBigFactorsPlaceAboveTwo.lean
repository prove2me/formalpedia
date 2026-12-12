-- Prove2me | Definitions.hex_4a.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanUpperBoundBigFactorsPlaceAboveTwo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanUpperBoundBigFactorsPlaceAboveTwo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:34:50.602128+00:00
-- url     : https://prove2.me/theorems/4aced707-d405-5c70-9435-f5bf31d0eb77
-- title:
--   Mean Upper Bound Big Factors Place Above Two
-- statement:
--   Definitions and structural lemmas for Mean Upper Bound Big Factors Place Above Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanUpperBoundBigFactorsPlaceAboveTwo.lean

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_dc.hex_ba.Def_Development_AutomorphicArithmetic_CMTraceForms_Places
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_72.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartColengthBoundPrimeTwo
import Definitions.hex_85.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ColengthBoundSplitPlaceChart
import Definitions.hex_be.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFlagCharactersLeadingMinorsColength
import Definitions.hex_e1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonemptyClosedValuedExtensionOfCDVR
import Definitions.hex_40.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPoint
import Definitions.hex_67.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagStepCharactersOfColengthStatement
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
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
namespace GlobalTheory.RefSum
end GlobalTheory.RefSum


