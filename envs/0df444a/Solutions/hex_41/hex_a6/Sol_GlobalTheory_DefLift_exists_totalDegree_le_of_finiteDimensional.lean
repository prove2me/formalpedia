-- Prove2me | solution 1 for GlobalTheory.DefLift.exists_totalDegree_le_of_finiteDimensional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:36:50.319567+00:00
-- url     : https://prove2.me/submissions/c100a464-5f4c-40d1-8b83-692eab4287d1

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_a7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSumUnitarySubstitutionsEqRowLie
import Definitions.hex_7b.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointHighestProportional
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnHighestRowIntertwinersProportional
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.DefLift
variable {ι : Type} {m n : ℕ}
namespace GlobalTheory.DefLift
theorem _root_.solution {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (Φ : X →ₗ[ℂ] Pol ι m n) : ∃ d, ∀ x, (Φ x).totalDegree ≤ d := by
  let b := Module.finBasis ℂ X
  refine ⟨Finset.univ.sup fun j => (Φ (b j)).totalDegree, fun x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  refine totalDegree_finsetSum_le fun j _ => ?_
  rw [map_smul]
  exact (totalDegree_smul_le _ _).trans
    (Finset.le_sup (f := fun j => (Φ (b j)).totalDegree) (Finset.mem_univ j))
end GlobalTheory.DefLift
