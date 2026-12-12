-- Prove2me | Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultiple
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InConeOfMonomialMultiple
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:43:54.820397+00:00
-- url     : https://prove2.me/theorems/169fa220-adff-5782-b347-33a97d99a266
-- title:
--   In Cone Of Monomial Multiple
-- statement:
--   Definitions and structural lemmas for In Cone Of Monomial Multiple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InConeOfMonomialMultiple.lean

import Mathlib
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasConesIff
import Definitions.hex_8c.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormAtIdOfIsMonomial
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.GenFan
end GlobalTheory.GenFan


