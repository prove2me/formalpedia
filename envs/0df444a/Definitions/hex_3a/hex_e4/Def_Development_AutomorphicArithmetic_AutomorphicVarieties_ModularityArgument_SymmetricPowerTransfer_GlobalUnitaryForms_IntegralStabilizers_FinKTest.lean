-- Prove2me | Definitions.hex_3a.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKTest
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinKTest
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:23:49.055073+00:00
-- url     : https://prove2.me/theorems/3ae40252-4d83-5439-9a08-a1364ef5f3f9
-- title:
--   Fin KTest
-- statement:
--   Definitions and structural lemmas for Fin KTest, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/IntegralStabilizers/FinKTest.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_32.hex_c7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FzdLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Z.Sym.Glob
open NumberField Matrix Loc
section Abs
variable {I G : Type} [Group G] {Gv : I → Type} [∀ v, Group (Gv v)] {K : ∀ v, Subgroup (Gv v)}
end Abs
section Local
variable {K : Type} [Field K] {Δ : K}
def Law (J : Subgroup (DX Δ)) (χ : Kˣ →* ℂˣ) (f : DX Δ → ℂ) : Prop :=
  ∀ z s u, IsScal z s → s⁻¹ * u ∈ J → ∀ y, f (u * y) = (χ z : ℂ)⁻¹ * f y ∧ f (y * u) = (χ z : ℂ)⁻¹ * f y
end Local
end UpperTheory.V.Z.Sym.Glob


