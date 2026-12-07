-- Prove2me | solution 1 for WeakCosmicCensorship.development_normal_sign
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T11:22:42.212257+00:00
-- url     : https://prove2.me/submissions/184272fd-c4e4-4664-ad2f-502f3b15a7d6

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The ambient inner product is unchanged when both arguments change sign. -/
private lemma gip_neg_neg (g : MetricField) (x : Coords) (u v : Coords) :
    gip g x (-u) (-v) = gip g x u v := by
  simp only [gip, Pi.neg_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Flipping the unit normal of the slice preserves the unit and orthogonality clauses of a
development but reverses the second fundamental form. -/
theorem _root_.solution (g : MetricField) (ι : Coords3 → Coords) (n : Coords3 → Coords)
    (hunit : ∀ x : Coords3, gip g (ι x) (n x) (n x) = -1)
    (horth : ∀ x : Coords3, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * n x A * jac34 ι x B b = 0) :
    (∀ x : Coords3, gip g (ι x) (- n x) (- n x) = -1) ∧
    (∀ x : Coords3, ∀ b : Fin 3,
      ∑ A : Fin 4, ∑ B : Fin 4, g (ι x) A B * (- n x) A * jac34 ι x B b = 0) ∧
    (∀ x : Coords3, ∀ a b : Fin 3,
      secondFundForm g ι (fun y => - n y) x a b = - secondFundForm g ι n x a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [gip_neg_neg, hunit x]
  · intro x b
    have hterm : ∀ A : Fin 4, ∀ B : Fin 4,
        g (ι x) A B * (- n x) A * jac34 ι x B b
          = -(g (ι x) A B * n x A * jac34 ι x B b) := by
      intro A B
      simp only [Pi.neg_apply]
      ring
    simp only [hterm, Finset.sum_neg_distrib, horth x b, neg_zero]
  · intro x a b
    simp only [secondFundForm, Matrix.of_apply, Pi.neg_apply]
    have hterm : ∀ A : Fin 4, ∀ B : Fin 4,
        g (ι x) A B * (pd3 a (fun y => jac34 ι y A b) x
            + ∑ C : Fin 4, ∑ D : Fin 4,
                christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b) * (- n x B)
          = - (g (ι x) A B * (pd3 a (fun y => jac34 ι y A b) x
            + ∑ C : Fin 4, ∑ D : Fin 4,
                christoffel g A C D (ι x) * jac34 ι x C a * jac34 ι x D b) * n x B) := by
      intro A B
      ring
    simp only [hterm, Finset.sum_neg_distrib]

end WeakCosmicCensorship
