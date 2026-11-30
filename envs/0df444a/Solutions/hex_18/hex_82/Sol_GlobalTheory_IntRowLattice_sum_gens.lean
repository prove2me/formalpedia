-- Prove2me | solution 1 for GlobalTheory.IntRowLattice.sum_gens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:08.50321+00:00
-- url     : https://prove2.me/submissions/96255f71-f668-494a-8afe-210c2c4b9b99

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm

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
open GlobalTheory GlobalTheory.IntRowLattice
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IntRowLattice
theorem _root_.solution {n d : ℕ} (X : Matrix (Fin n) (Fin d) k) (c : k) (f : Fin n ⊕ Fin d → 𝒪[k]) (j : Fin d) :
    (∑ s, f s • gens X c s) j = ∑ l, (f (Sum.inl l) : k) * X l j + c * (f (Sum.inr j) : k) := by
  simp [Fintype.sum_sum_type, Finset.sum_apply, gens, Subring.smul_def, Pi.single_apply, mul_comm]
end GlobalTheory.IntRowLattice
