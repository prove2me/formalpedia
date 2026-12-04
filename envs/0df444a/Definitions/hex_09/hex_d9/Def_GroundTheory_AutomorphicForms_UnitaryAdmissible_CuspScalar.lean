-- Prove2me | Definitions.hex_09.hex_d9.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
-- name    : GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspScalar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T15:04:20.599032+00:00
-- url     : https://prove2.me/theorems/09d9d8ba-3ca4-5424-9918-6bae6c0acdfc
-- title:
--   Cusp Scalar
-- statement:
--   Definitions and structural lemmas for Cusp Scalar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/UnitaryAdmissible/CuspScalar.lean

import Mathlib
import Definitions.hex_1b.hex_d1.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_Scalar
import Definitions.hex_ed.hex_bf.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_NonemptyAdelicDecomposition
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableCartan
import Definitions.hex_ba.hex_d0.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableLaplacian
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic
namespace UnitaryAdmissible
open AutomorphicForm Module Set
attribute [local instance 100] LieRing.ofAssociativeRing
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (U : Submodule ℂ (cuspForms K n))
  (hρ : ∀ X, ∀ φ ∈ U, (gkModuleCusp K n).ρ X φ ∈ U) (hσ : ∀ k, ∀ φ ∈ U, (gkModuleCusp K n).σ k φ ∈ U)
  (hτ : ∀ g, ∀ φ ∈ U, finRepCusp K n g φ ∈ U)
noncomputable def lapZ {d : ℕ} (b : Module.Basis (Fin d) ℝ (isExpLieAlgebra K n).lieSubalgebra)
    (ε : Fin d → ℝ) (i : Fin d) : (isExpLieAlgebra K n).lieSubalgebra :=
  Real.sqrt (1 - ε i) • b i
end UnitaryAdmissible
end GroundTheory.Automorphic


