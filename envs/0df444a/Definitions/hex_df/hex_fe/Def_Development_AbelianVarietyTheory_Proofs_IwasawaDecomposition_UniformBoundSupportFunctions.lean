-- Prove2me | Definitions.hex_df.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformBoundSupportFunctions
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniformBoundSupportFunctions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:09:18.473583+00:00
-- url     : https://prove2.me/theorems/dffe380f-79e1-5fb2-b07c-778110f11d59
-- title:
--   Uniform Bound Support Functions
-- statement:
--   Definitions and structural lemmas for Uniform Bound Support Functions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UniformBoundSupportFunctions.lean

import Mathlib
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
namespace GlobalTheory.ConeGrow
section Help
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X] {m : ℕ}
end Help
end GlobalTheory.ConeGrow
namespace GlobalTheory.ConeGrow
end GlobalTheory.ConeGrow


