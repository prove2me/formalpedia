-- Prove2me | Definitions.hex_a5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiDescentDvrTraceLocalisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZariskiDescentDvrTraceLocalisation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T16:30:50.51897+00:00
-- url     : https://prove2.me/theorems/a5d38afa-3529-502a-897e-77fb4720bece
-- title:
--   Zariski Descent Dvr Trace Localisation
-- statement:
--   Definitions and structural lemmas for Zariski Descent Dvr Trace Localisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZariskiDescentDvrTraceLocalisation.lean

import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_23.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalFiniteTypeSubringInValuationSubringStatement
import Definitions.hex_33.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLeOneOfGoingDownZariskiStatement
import Definitions.hex_5e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivOfCenterHeightLeOneStatement
import Definitions.hex_3a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeOfLocalizationFiniteTypeComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy
open Polynomial
namespace GlobalTheory
end GlobalTheory


