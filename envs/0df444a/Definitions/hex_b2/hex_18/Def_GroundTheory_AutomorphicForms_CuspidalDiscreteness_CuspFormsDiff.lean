-- Prove2me | Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
-- name    : GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T09:10:28.929154+00:00
-- url     : https://prove2.me/theorems/b21867a0-f5af-5040-8587-4b32b6066ac0
-- title:
--   Cusp Forms Diff
-- statement:
--   Definitions and structural lemmas for Cusp Forms Diff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
instance instModuleFiniteArchMatrix : Module.Finite ℝ (ArchMatrix K n) :=
  (inferInstance : FiniteDimensional ℝ (ArchMatrix K n))
instance instFreeArchMatrix : Module.Free ℝ (ArchMatrix K n) := Module.Free.of_divisionRing ℝ _
def archExp (Y : ArchMatrix K n) : AdelicGLn.AdelicGL K n :=
  infEmb K n ((isExpLieAlgebra K n).expG ⟨Y, Submodule.mem_top⟩)
def lieOf : ArchMatrix K n →ₗ[ℝ] (isExpLieAlgebra K n).lieSubalgebra where
  toFun Y := ⟨Y, (isExpLieAlgebra K n).mem_lieSubalgebra.2 Submodule.mem_top⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def diffSum (ψ : AdelicGLn.AdelicGL K n → ℂ) (x : AdelicGLn.AdelicGL K n) {k : ℕ}
    (Y : Fin k → ArchMatrix K n) : ℂ :=
  ∑ ε : Fin k → Bool, (altSign ε : ℂ) * ψ (x * archExp (altPoint Y ε))
variable (K n) in

abbrev archBasis : Module.Basis (Fin (Module.finrank ℝ (ArchMatrix K n))) ℝ (ArchMatrix K n) :=
  Module.finBasis ℝ (ArchMatrix K n)
variable (K n) in

abbrev archDim : ℕ := Module.finrank ℝ (ArchMatrix K n)
def uJ : (k : ℕ) → (Fin k → Fin (archDim K n)) → UEnv K n
  | 0, _ => 1
  | k + 1, J => uJ k (Fin.tail J) * UniversalEnvelopingAlgebra.ι ℝ (lieOf (archBasis K n (J 0)))
def HasGrowth (φ : AdelicGLn.AdelicGL K n → ℂ) (N : ℕ) : Prop :=
  ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C * height g ^ N
end CuspidalSpectrum
end
end GroundTheory.Automorphic


