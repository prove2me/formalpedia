-- Prove2me | solution 1 for ShallowSym.prelim_de_morgan
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T23:05:47.143396+00:00
-- url     : https://prove2.me/submissions/cedcfd15-2ed8-4046-b6d4-48bbf70563f5

import Mathlib
import Definitions.hex_61.hex_55.Def_ShallowSym_Layer

open ShallowSym

/-- Push a negation to the literals: flip every literal's bit, keep the tree shape. -/
def layerNeg {n : ℕ} : (m : ℕ) → Layer n m → Layer n m
  | 0, ℓ => ((show Fin n × Bool from ℓ).1, !(show Fin n × Bool from ℓ).2)
  | m + 1, cs => (show List (Layer n m) from cs).map (layerNeg m)

theorem layerNeg_spec {n : ℕ} (m : ℕ) (φ : Layer n m) :
    size m (layerNeg m φ) = size m φ ∧
      ∀ b x, eval m b (layerNeg m φ) x = !eval m (!b) φ x := by
  induction m with
  | zero =>
    refine ⟨rfl, fun b x => ?_⟩
    obtain ⟨i, c⟩ := (show Fin n × Bool from φ)
    simp only [layerNeg, eval]
    cases x i <;> cases c <;> rfl
  | succ m ih =>
    change List (Layer n m) at φ
    refine ⟨?_, fun b x => ?_⟩
    · show 1 + ((φ.map (layerNeg m)).map (size m)).sum =
        1 + (φ.map (size m)).sum
      rw [List.map_map]
      congr 2
      exact List.map_congr_left fun c _ => (ih c).1
    · cases b
      · show (φ.map (layerNeg m)).all (fun c => eval m true c x) =
          !φ.any (fun c => eval m false c x)
        rw [List.all_map]
        simp only [Function.comp_def, (ih _).2, Bool.not_true]
        rw [List.not_any_eq_all_not]
      · show (φ.map (layerNeg m)).any (fun c => eval m false c x) =
          !φ.all (fun c => eval m true c x)
        rw [List.any_map]
        simp only [Function.comp_def, (ih _).2, Bool.not_false]
        rw [List.not_all_eq_any_not]

theorem solution (n d : ℕ) (φ : Layer n d) :
    (∃ ψ : Layer n d, size d ψ = size d φ ∧ ∀ x, evalPi d ψ x = !evalSigma d φ x) ∧
    (∃ ψ : Layer n d, size d ψ = size d φ ∧ ∀ x, evalSigma d ψ x = !evalPi d φ x) :=
  ⟨⟨layerNeg d φ, (layerNeg_spec d φ).1, fun x => (layerNeg_spec d φ).2 false x⟩,
   ⟨layerNeg d φ, (layerNeg_spec d φ).1, fun x => (layerNeg_spec d φ).2 true x⟩⟩
