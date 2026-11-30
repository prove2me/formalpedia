-- Prove2me | solution 1 for Formalism.BranchingDeterminantCap.PrismTransfer.rowMap_map_le
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:22:22.72281+00:00
-- url     : https://prove2.me/submissions/3b927e8b-6d57-4c5b-80b2-4eb14656a72c

import Mathlib
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_b5.hex_e2.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_TransferMean
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Theorems.hex_ce.hex_36.Thm_Formalism_BranchingDeterminantCap_PrismTransfer_rowMap_apply
import Theorems.hex_4b.hex_5f.Thm_Formalism_BranchingDeterminantCap_PrismTransfer_pow_smul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped Matrix
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
open Formalism.HN
open PrismTransfer
open Formalism.BranchingDeterminantCap.PrismTransfer
variable {K : Type} [Field K] [NumberField K] [StarRing K]
  {V ι : Type} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  [Fintype ι] [DecidableEq ι]
namespace Formalism.BranchingDeterminantCap.PrismTransfer
theorem _root_.solution {n : ℕ} (G : ℕ) (x : Fin n → V →ₗ[K] V) (A B : Submodule (𝓞 K) V)
    (h : ∀ i, ∀ a ∈ A, ((G : 𝓞 K) ^ 3) • x i a ∈ B) :
    (Submodule.pi Set.univ fun _ : Fin n => A).map
      ((rowMap ((G : K) ^ 3) x).restrictScalars (𝓞 K)) ≤ B := by
  intro y hy
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp hy
  rw [Submodule.mem_pi] at ha
  change rowMap ((G : K) ^ 3) x a ∈ B
  rw [rowMap_apply]
  refine sum_mem fun i _ => ?_
  rw [← PrismTransfer.pow_smul_eq]
  exact h i (a i) (ha i (Set.mem_univ i))
end Formalism.BranchingDeterminantCap.PrismTransfer
