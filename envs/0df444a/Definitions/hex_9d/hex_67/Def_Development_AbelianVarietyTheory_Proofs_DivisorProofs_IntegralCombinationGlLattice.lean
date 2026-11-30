-- Prove2me | Definitions.hex_9d.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:45:57.748385+00:00
-- url     : https://prove2.me/theorems/9d671f5e-3de0-450d-84de-94a0d2e51572
-- title:
--   Integral Combination Gl Lattice
-- statement:
--   Definitions and structural lemmas for Integral Combination Gl Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralCombinationGlLattice.lean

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
open Filter Topology GlobalTheory.SplitWeil GlobalTheory.SplitFlip
noncomputable section
namespace GlobalTheory.SBInvSpan
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section IntLemmas
variable {m p q : Type}
end IntLemmas
section Rel
variable {m p : Type} [Fintype m] [DecidableEq m]
def Rel (t c : k) (X Y : Matrix m p k) : Prop :=
  ∃ (A : Matrix m m k) (B : Matrix m p k), (∀ i j, A i j ∈ 𝒪[k]) ∧ (∀ i j, B i j ∈ 𝒪[k]) ∧
    Y = X + t • (A * X + c • B)
variable [Fintype p]
end Rel
section Box
variable {m p : Type} [Fintype m] [Fintype p]
open Classical in

def boxInd (t : k) (X' : Matrix m p k) : Matrix m p k → ℂ := fun Z =>
  if ∀ i j, (t⁻¹ • (Z - X')) i j ∈ 𝒪[k] then 1 else 0
end Box
end GlobalTheory.SBInvSpan


