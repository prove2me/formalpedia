-- Prove2me | solution 1 for CoherentQLDPC.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:47:41.955949+00:00
-- url     : https://prove2.me/submissions/57f5c488-b1c3-43f6-aa72-504db42460ca

import Mathlib
import Definitions.hex_b0.hex_ab.Def_CoherentQLDPC_Channels

open Matrix
open scoped ENNReal

open CoherentQLDPC

theorem solution {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (L : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ) :
    ((⇑L ∘ (id - depol a) = 0) ↔ ∀ X : Matrix a a ℂ, L X = X.trace • L (tau a)) ∧
      (⇑L ∘ (id - depol a) = 0 → ∀ (R : Type) [Fintype R] [DecidableEq R],
        RandomDimReduction.Channel.stabilize (r := R) ⇑L ∘
            RandomDimReduction.Channel.stabilize (r := R) (id - depol a) = 0) := by
  have key : ∀ X : Matrix a a ℂ, (⇑L ∘ (id - depol a)) X = L X - X.trace • L (tau a) := by
    intro X
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, depol, map_sub, map_smul]
  refine ⟨⟨fun h X => ?_, fun h => ?_⟩, fun h R _ _ => ?_⟩
  · have hX := congrFun h X
    rw [key, Pi.zero_apply] at hX
    exact sub_eq_zero.mp hX
  · funext X
    rw [key, Pi.zero_apply, sub_eq_zero]
    exact h X
  · funext Y i j
    have hY : L ((id - depol a : Matrix a a ℂ → Matrix a a ℂ)
        (fun x' y' => Y (i.1, x') (j.1, y'))) = 0 :=
      congrFun h (fun x' y' => Y (i.1, x') (j.1, y'))
    show L ((id - depol a : Matrix a a ℂ → Matrix a a ℂ)
      (fun x' y' => Y (i.1, x') (j.1, y'))) i.2 j.2 = 0
    rw [hY]
    rfl

