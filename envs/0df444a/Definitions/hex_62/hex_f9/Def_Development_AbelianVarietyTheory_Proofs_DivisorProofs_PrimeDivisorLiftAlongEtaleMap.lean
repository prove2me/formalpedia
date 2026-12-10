-- Prove2me | Definitions.hex_62.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorLiftAlongEtaleMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeDivisorLiftAlongEtaleMap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T17:12:58.388629+00:00
-- url     : https://prove2.me/theorems/62f94845-5a8b-534f-aac1-06e107008a1d
-- title:
--   Prime Divisor Lift Along Etale Map
-- statement:
--   Definitions and structural lemmas for Prime Divisor Lift Along Etale Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeDivisorLiftAlongEtaleMap.lean

import Mathlib
import Definitions.hex_ee.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldMapCompConstFn
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NadelVanishingCanonicalAddBoundary
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StalkMapFlatFormallyEtaleEssFiniteTypeOfEtaleResStatement
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrExtensionOfEssentiallyEtaleLocalStatement
import Definitions.hex_9b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdFracFunctionFieldMapOfEssentiallyEtaleStatement
import Definitions.hex_30.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopFormOrderRationalPullbackOfEssentiallyEtaleStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.EtaleKlt
end GlobalTheory.EtaleKlt


