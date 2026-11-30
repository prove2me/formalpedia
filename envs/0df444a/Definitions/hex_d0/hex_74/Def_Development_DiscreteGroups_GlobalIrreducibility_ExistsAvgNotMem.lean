-- Prove2me | Definitions.hex_d0.hex_74.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsAvgNotMem
-- name    : Development_DiscreteGroups_GlobalIrreducibility_ExistsAvgNotMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T06:54:56.22196+00:00
-- url     : https://prove2.me/theorems/d07433b5-4aad-5a42-8911-00a7d6ab6935
-- title:
--   Exists Avg Not Mem
-- statement:
--   Definitions and structural lemmas for Exists Avg Not Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsAvgNotMem.lean

import Definitions.hex_a0.hex_73.Def_Development_DiscreteGroups_GlobalIrreducibility_DualSumEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
namespace DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ψ : AddChar k Circle) (σ : k → V →ₗ[ℂ] V) {c : kˣ} (hc : HasConductor ψ c)
variable (hadd : ∀ a b, σ (a + b) = σ a * σ b)
end DiscreteGroups.sglob.LConvGenF


