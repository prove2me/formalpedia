-- Prove2me | Definitions.hex_21.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthBoundsInertPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthBoundsInertPrime
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T22:02:19.01841+00:00
-- url     : https://prove2.me/theorems/21815c15-2c89-5705-9059-5aab248715d7
-- title:
--   Factor Depth Bounds Inert Prime
-- statement:
--   Definitions and structural lemmas for Factor Depth Bounds Inert Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorDepthBoundsInertPrime.lean

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_a7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerContentDetPowDependsOnPIKStatement
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthBoundsStatement
import Definitions.hex_c4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContentLeDetDepthAdd
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupRootsOfUnityTypedLieRanksStatement
import Definitions.hex_40.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsIntegralChartIntegralFramedPoint
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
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


