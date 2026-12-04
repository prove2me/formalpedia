-- Prove2me | solution 1 for GroundTheory.Automorphic.UnitaryAdmissible.exists_lieActionCusp_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:53:16.968298+00:00
-- url     : https://prove2.me/submissions/efbbd09e-dd65-45bf-94d8-29e117a08820

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
import Theorems.hex_b9.hex_43.Thm_GroundTheory_Automorphic_UnitaryAdmissible_exists_uActionCusp_eq_smul
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7d.hex_b9.Thm_P2M_GroundTheory_Automorphic_mem_center_of_forall___commute_47468f82d060


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.UnitaryAdmissible
open AutomorphicForm Module Set
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Submodule ℂ (cuspForms K n))
  (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
  (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)
namespace GroundTheory.Automorphic.UnitaryAdmissible
theorem _root_.solution (hirr : (cuspSubmodule K n U hρ hσ hτ).IsIrreducible)
    (Z₀ : (isExpLieAlgebra K n).lieSubalgebra)
    (hZ : ∀ X : (isExpLieAlgebra K n).lieSubalgebra, ⁅Z₀, X⁆ = 0)
    (hAd : ∀ g : archGroup K n, (isExpLieAlgebra K n).Ad g ((isExpLieAlgebra K n).ofLie Z₀) =
      (isExpLieAlgebra K n).ofLie Z₀) :
    ∃ c : ℂ, ∀ φ ∈ U, lieActionCusp K n Z₀ φ = c • φ := by
  refine exists_uActionCusp_eq_smul U hρ hσ hτ hirr (UniversalEnvelopingAlgebra.ι ℝ Z₀)
    (mem_center_of_forall_ι_commute fun X => ?_) fun k φ => ?_
  · have e : ⁅UniversalEnvelopingAlgebra.ι ℝ X, UniversalEnvelopingAlgebra.ι ℝ Z₀⁆ = 0 := by
      rw [← LieHom.map_lie, ← lie_skew, hZ, neg_zero, map_zero]
    rw [Ring.lie_def, sub_eq_zero] at e
    exact e
  · have := (gkModuleCusp K n).map_ρ k ((isExpLieAlgebra K n).ofLie Z₀) φ
    rw [hAd] at this
    exact this
end GroundTheory.Automorphic.UnitaryAdmissible
