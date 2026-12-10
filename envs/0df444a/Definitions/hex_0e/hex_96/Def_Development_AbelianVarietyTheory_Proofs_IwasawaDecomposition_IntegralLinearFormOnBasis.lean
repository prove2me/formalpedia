-- Prove2me | Definitions.hex_0e.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasis
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralLinearFormOnBasis
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T17:24:04.439475+00:00
-- url     : https://prove2.me/theorems/0e967293-ca60-5943-89fa-c93e4698a815
-- title:
--   Integral Linear Form On Basis
-- statement:
--   Definitions and structural lemmas for Integral Linear Form On Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralLinearFormOnBasis.lean

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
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
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
noncomputable section
namespace GlobalTheory.BalExt
variable {O : Type} [CommRing O] (bar : O → O) (X : Type) [AddCommGroup X] [Module O X]
end GlobalTheory.BalExt


