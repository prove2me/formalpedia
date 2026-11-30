-- Prove2me | Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
-- name    : GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:15:10.948623+00:00
-- url     : https://prove2.me/theorems/3b7cac8a-933d-487e-afb6-64401ec7b1fb
-- title:
--   Arith Degree Det Ideal
-- statement:
--   Definitions and structural lemmas for Arith Degree Det Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithDegreeDetIdeal.lean

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
def detIdeal {r : ℕ} (E : Submodule (𝓞 K) (Fin r → 𝓞 K)) : Ideal (𝓞 K) :=
  Ideal.span {d | ∃ v : Fin r → Fin r → 𝓞 K, (∀ i, v i ∈ E) ∧ (Matrix.of v).det = d}
def consZero (r : ℕ) : (Fin r → 𝓞 K) →ₗ[𝓞 K] (Fin (r + 1) → 𝓞 K) where
  toFun y := Fin.cons 0 y
  map_add' y z := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
  map_smul' c y := by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp
end
end GroundTheory.Heights₂.Heights


