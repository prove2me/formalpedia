-- Prove2me | Definitions.hex_d8.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarisationBaseFunctionProperties
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarisationBaseFunctionProperties
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:02:39.334754+00:00
-- url     : https://prove2.me/theorems/d85f110b-fd3b-5af8-94d0-13e8fc326951
-- title:
--   Polarisation Base Function Properties
-- statement:
--   Definitions and structural lemmas for Polarisation Base Function Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PolarisationBaseFunctionProperties.lean

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
namespace GlobalTheory.PolFan
section Member
section ClassMin
open scoped Pointwise
variable {M n : ℕ} {C C' : (Fin n → ℤ) → (Fin n → ℤ) → ℝ}
end ClassMin
variable {X : Type} [AddCommGroup X] [Module.Finite ℤ X]
end Member
end GlobalTheory.PolFan


