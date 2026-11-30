-- Prove2me | Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:18:15.842511+00:00
-- url     : https://prove2.me/theorems/80a5a140-190e-4911-9cd7-e54f7657a160
-- title:
--   Flat Form Wedge Power Vanishes
-- statement:
--   Definitions and structural lemmas for Flat Form Wedge Power Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormWedgePowerVanishes.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.FlatTopPower
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
theorem block_update {k : ℕ} (v : Fin k × Fin 2 → T) (a : Fin k) (b : Fin 2) (z : T) :
    (fun i c => Function.update v (a, b) z (i, c)) =
      Function.update (fun i c => v (i, c)) a (Function.update (fun c => v (a, c)) b z) := by
  ext i c
  by_cases hi : i = a
  · subst hi
    by_cases hc : c = b
    · subst hc; simp
    · simp [Function.update_apply, hc]
  · simp [Function.update_apply, hi]
theorem pairProd_key {k : ℕ} (α : T [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin k × Fin 2 → T) (a : Fin k)
    (b : Fin 2) (z : T) :
    ∏ i, α (fun c => Function.update v (a, b) z (i, c)) =
      α (Function.update (fun c => v (a, c)) b z) *
        ∏ i ∈ Finset.univ \ {a}, α (fun c => v (i, c)) := by
  rw [← Finset.prod_update_of_mem (Finset.mem_univ a) (fun i => α (fun c => v (i, c)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := congrFun (block_update v a b z) i
  by_cases hi : i = a
  · subst hi
    simp only [Function.update_self] at this ⊢
    exact congrArg α this
  · simp only [Function.update_of_ne hi] at this ⊢
    exact congrArg α this
def pairProd (α : T [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ) :
    MultilinearMap ℝ (fun _ : Fin k × Fin 2 => T) ℝ where
  toFun v := ∏ i, α (fun c => v (i, c))
  map_update_add' := by
    intro inst v j x y
    obtain rfl : inst = (fun a b => instDecidableEqProd a b) := Subsingleton.elim _ _
    obtain ⟨a, b⟩ := j
    rw [pairProd_key, pairProd_key, pairProd_key, α.map_update_add, add_mul]
  map_update_smul' := by
    intro inst v j r x
    obtain rfl : inst = (fun a b => instDecidableEqProd a b) := Subsingleton.elim _ _
    obtain ⟨a, b⟩ := j
    rw [pairProd_key, pairProd_key, α.map_update_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
end GlobalTheory.FlatTopPower


