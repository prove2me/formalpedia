-- Prove2me | Definitions.hex_e6.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceNil
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T11:45:45.61403+00:00
-- url     : https://prove2.me/theorems/e655a8bf-aa08-4a2d-bf97-235bf0b80380
-- title:
--   Trace Nil
-- statement:
--   Definitions and structural lemmas for Trace Nil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/TraceFormulaEigenvalues/TraceNil.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
namespace UpperTheory.V.Z.Sym.Tf
variable {Λ M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
abbrev Vg (u : Λ → End ℂ M) (χ : Λ → ℂ) : Submodule ℂ M := ⨅ a, (u a).maxGenEigenspace (χ a)
end UpperTheory.V.Z.Sym.Tf


