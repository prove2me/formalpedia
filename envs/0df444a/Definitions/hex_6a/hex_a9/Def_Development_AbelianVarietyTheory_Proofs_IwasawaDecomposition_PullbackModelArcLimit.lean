-- Prove2me | Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcLimit
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcLimit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T13:31:13.153291+00:00
-- url     : https://prove2.me/theorems/6aa9a797-113b-5d11-8d62-27dfdb163bc8
-- title:
--   Pullback Model Arc Limit
-- statement:
--   Definitions and structural lemmas for Pullback Model Arc Limit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PullbackModelArcLimit.lean

import Mathlib
import Definitions.hex_d8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntOfIsIntegral
import Definitions.hex_e8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericSectionExtendsNormalStatement
import Definitions.hex_90.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExtAt
import Definitions.hex_f1.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackModelArcPolarizationStatement
import Definitions.hex_a0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorExtendsTensorStatement
import Definitions.hex_b3.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorExtendsPowerStatement
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdealAlongDvrArcsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef
namespace GlobalTheory.TraitGen
end GlobalTheory.TraitGen


