-- Prove2me | solution 1 for GlobalTheory.T.sum_lattice_pairs_index_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:48:24.185447+00:00
-- url     : https://prove2.me/submissions/50e25929-eacb-425b-8447-f0621a4d9168

import Mathlib
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe
import Definitions.hex_a6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLeStatement
import Theorems.hex_32.hex_7f.Thm_GlobalTheory_LatticePairSum_sum_index_pairs_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (IsLocalRing.ResidueField O)] [Field K] [Algebra O K] [IsFractionRing O K] (r : ℕ) (σ : ℝ), (r : ℝ) - 1 < σ → ∀ C : Finset (GL (Fin r) K), (∀ g ∈ C, ∀ g' ∈ C, (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) = (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g' : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O) → g = g') → ∑ g ∈ C, (((((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O)).toAddSubgroup.relIndex (Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).toAddSubgroup : ℕ) : ℝ) * (((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).toAddSubgroup.relIndex ((Submodule.span O (Set.range (Pi.basisFun K (Fin r)))).map (((g : Matrix (Fin r) (Fin r) K).mulVecLin).restrictScalars O)).toAddSubgroup : ℕ) : ℝ)) ^ (-σ) ≤ (∏ i ∈ Finset.range r, (1 - (Nat.card (IsLocalRing.ResidueField O) : ℝ) ^ ((i : ℝ) - σ))⁻¹) ^ 2 := by
  first | exact @GlobalTheory.LatticePairSum.sum_index_pairs_le | exact GlobalTheory.LatticePairSum.sum_index_pairs_le | (intros; apply GlobalTheory.LatticePairSum.sum_index_pairs_le <;> assumption)
end _root_.GlobalTheory.T
