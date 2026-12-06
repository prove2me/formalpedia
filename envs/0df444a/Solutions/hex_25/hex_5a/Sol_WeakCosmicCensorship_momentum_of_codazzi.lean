-- Prove2me | solution 1 for WeakCosmicCensorship.momentum_of_codazzi
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T01:48:22.598923+00:00
-- url     : https://prove2.me/submissions/c9ba9118-0550-4e3d-b427-09e51ffa5c38

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

open WeakCosmicCensorship

/-- Contracting the Codazzi equation with the inverse induced metric gives the momentum
constraint of the slice. -/
theorem solution (g : MetricField) (ι n : Coords3 → Coords) (x : Coords3)
    (h k : Field3) (b : Fin 3)
    (hCodazzi : ∀ a c : Fin 3,
      (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
        riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
          * jac34 ι x C c * n x D)
        = covDeriv3 h k a b c x - covDeriv3 h k b a c x)
    (hvac : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
        (∑ A : Fin 4, ∑ B : Fin 4, ∑ C : Fin 4, ∑ D : Fin 4,
          riemannLower g A B C D (ι x) * jac34 ι x A a * jac34 ι x B b
            * jac34 ι x C c * n x D)) = 0)
    (hg : ∀ a c : Fin 3, ginv3 h x a c = ginv3 h x c a)
    (hk : ∀ z : Coords3, ∀ a b : Fin 3, k z a b = k z b a)
    (htrace : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k b a c x)
        = pd3 b (fun y => tr3 h k y) x) :
    (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x)
      - pd3 b (fun y => tr3 h k y) x = 0 := by
  have swap : ∀ f : Fin 3 → Fin 3 → ℝ,
      (∑ a : Fin 3, ∑ c : Fin 3, f a c) = ∑ a : Fin 3, ∑ c : Fin 3, f c a := by
    intro f
    rw [Finset.sum_comm]
  have csymm : ∀ a b c : Fin 3, covDeriv3 h k a b c x = covDeriv3 h k a c b x := by
    intro a b c
    have h1 : pd3 a (fun y => k y b c) x = pd3 a (fun y => k y c b) x := by
      congr 1
      funext y
      exact hk y b c
    have e1 : (∑ d : Fin 3, christoffel3 h d a b x * k x d c)
        = ∑ d : Fin 3, christoffel3 h d a b x * k x c d :=
      Finset.sum_congr rfl fun d _ => by rw [hk x d c]
    have e2 : (∑ d : Fin 3, christoffel3 h d a c x * k x b d)
        = ∑ d : Fin 3, christoffel3 h d a c x * k x d b :=
      Finset.sum_congr rfl fun d _ => by rw [hk x b d]
    simp only [covDeriv3, h1, e1, e2]
    ring
  have dr : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
      = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
    calc (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k a b c x)
        = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x c a * covDeriv3 h k c b a x :=
          swap (fun a c => ginv3 h x a c * covDeriv3 h k a b c x)
      _ = ∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c * covDeriv3 h k c a b x := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [hg a c, csymm c b a]
  have key : (∑ a : Fin 3, ∑ c : Fin 3, ginv3 h x a c *
      (covDeriv3 h k a b c x - covDeriv3 h k b a c x)) = 0 := by
    rw [← hvac]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
    rw [hCodazzi a c]
  simp only [mul_sub, Finset.sum_sub_distrib] at key
  rw [dr, htrace] at key
  linarith

