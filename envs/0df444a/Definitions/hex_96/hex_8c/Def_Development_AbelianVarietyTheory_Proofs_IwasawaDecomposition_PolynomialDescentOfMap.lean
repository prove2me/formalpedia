-- Prove2me | Definitions.hex_96.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialDescentOfMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialDescentOfMap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T13:30:58.651917+00:00
-- url     : https://prove2.me/theorems/968c9cf3-9253-5795-8640-9451bd5897c5
-- title:
--   Polynomial Descent Of Map
-- statement:
--   Definitions and structural lemmas for Polynomial Descent Of Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolynomialDescentOfMap.lean

import Mathlib
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGenericFibreOpenEmbeddingStatement
import Definitions.hex_bc.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenEmbeddingOfLevelOneStatement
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM
namespace GlobalTheory.TorRef
end GlobalTheory.TorRef


