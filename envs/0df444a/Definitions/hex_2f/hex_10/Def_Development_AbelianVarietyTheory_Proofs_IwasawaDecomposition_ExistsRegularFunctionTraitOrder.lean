-- Prove2me | Definitions.hex_2f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrder
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrder
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:01:35.812034+00:00
-- url     : https://prove2.me/theorems/2f108983-5a28-57f8-8511-c387f54e94bc
-- title:
--   Exists Regular Function Trait Order
-- statement:
--   Definitions and structural lemmas for Exists Regular Function Trait Order, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsRegularFunctionTraitOrder.lean

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_b9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularFnAgreeOnOverlapStatement
import Definitions.hex_eb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalRegularFnOrdinaryStatement
import Definitions.hex_48.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularFnUnitNearGenerizationStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


