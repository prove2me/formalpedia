-- Prove2me | Definitions.hex_1e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeExistenceAtPoint
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalConeExistenceAtPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:46:05.267468+00:00
-- url     : https://prove2.me/theorems/1ecd95d9-6bd4-5e3a-90d8-d9e588b4a48e
-- title:
--   Local Cone Existence At Point
-- statement:
--   Definitions and structural lemmas for Local Cone Existence At Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalConeExistenceAtPoint.lean

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_dc.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDvrExtensionEtaleStatement
import Definitions.hex_9d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrLiftEtaleStalkStatement
import Definitions.hex_60.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkUnifStatement
import Definitions.hex_ed.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryEtaleStalkFormsStatement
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


