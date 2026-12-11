-- Prove2me | Definitions.hex_69.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDepthSumRoundingOscillationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDepthSumRoundingOscillationStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T05:50:25.229517+00:00
-- url     : https://prove2.me/theorems/692be225-151a-588f-b6c2-5105c108f3b7
-- title:
--   Product Depth Sum Rounding Oscillation Statement
-- statement:
--   Definitions and structural lemmas for Product Depth Sum Rounding Oscillation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductDepthSumRoundingOscillationStatement.lean

import Mathlib
import Definitions.hex_0a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDepthSumRoundingOscillation
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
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


