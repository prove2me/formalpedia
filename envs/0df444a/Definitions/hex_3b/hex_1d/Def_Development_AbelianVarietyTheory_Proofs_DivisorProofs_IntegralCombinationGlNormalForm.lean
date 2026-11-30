-- Prove2me | Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:47:56.475067+00:00
-- url     : https://prove2.me/theorems/3b1dac02-47e8-4d84-8f78-35646271a7d4
-- title:
--   Integral Combination Gl Normal Form
-- statement:
--   Definitions and structural lemmas for Integral Combination Gl Normal Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlNormalForm.lean

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
namespace GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def gens {n d : ℕ} (X : Matrix (Fin n) (Fin d) k) (c : k) : Fin n ⊕ Fin d → (Fin d → k)
  | Sum.inl l => X l
  | Sum.inr j => c • Pi.single j 1
def rowLat {n d : ℕ} (X : Matrix (Fin n) (Fin d) k) (c : k) : Submodule 𝒪[k] (Fin d → k) :=
  Submodule.span 𝒪[k] (Set.range (gens X c))
end GlobalTheory.IntRowLattice
namespace GlobalTheory.IntRowLattice
end GlobalTheory.IntRowLattice


