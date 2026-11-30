-- Prove2me | solution 1 for BourgainUnion.Euclidean.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:49:05.499798+00:00
-- url     : https://prove2.me/submissions/7cfbf0c2-9112-407e-8a60-b612f182db83

import Mathlib
import Definitions.hex_c8.hex_13.Def_BourgainUnion_Euclidean_ExtensionModel
import Theorems.hex_3a.hex_39.Thm_BourgainUnion_Euclidean_Route_direct_sum_bound

set_option autoImplicit false
open scoped BigOperators ENNReal
noncomputable section
open BourgainUnion.Euclidean

theorem solution {X : Type*} [Fintype X] [DecidableEq X] [PseudoMetricSpace X]
    (A : Finset X) (hA : A.Nonempty) (hB : (Finset.univ \ A).Nonempty)
    (fA fB FA FB : X → H2)
    (hisoA : ∀ x ∈ A, ∀ y ∈ A, dist (fA x) (fA y) = dist x y)
    (hisoB : ∀ x ∈ Finset.univ \ A, ∀ y ∈ Finset.univ \ A,
      dist (fB x) (fB y) = dist x y)
    (hextA : Set.EqOn FA fA (A : Set X))
    (hextB : Set.EqOn FB fB (↑(Finset.univ \ A) : Set X))
    (t s v : ℝ) (ht : 1 ≤ t) (hs : 1 ≤ s) (hv : 0 < v) (hvcap : v ≤ (s+1)^2)
    (hFA : LipOn t FA (↑(Finset.univ \ A) : Set X))
    (hFB : LipOn t FB (A : Set X))
    (hcrossA : ∀ a ∈ A, ∀ b ∈ Finset.univ \ A, dist (FA a) (FA b) ≤ s*dist a b)
    (hcrossB : ∀ a ∈ A, ∀ b ∈ Finset.univ \ A, dist (FB a) (FB b) ≤ s*dist a b) :
    (c2 X)^2 ≤ ENNReal.ofReal (max (1+t^2+v) (2*s^2+2*v) * ((s+1)^2+v)/(2*v)) := by
  set B : Set X := (↑(Finset.univ \ A) : Set X) with hBdef
  have hAB : Disjoint (A : Set X) B := by
    rw [Set.disjoint_left]; intro x hx hxB
    simp [hBdef] at hxB; exact hxB hx
  have hcov : (A : Set X) ∪ B = Set.univ := by
    ext x; by_cases hx : x ∈ A <;> simp [hBdef, hx]
  have hemb := Route.direct_sum_bound (A : Set X) B hAB hcov (by exact_mod_cast hA)
    (by exact_mod_cast hB) fA fB FA FB
    (fun x hx y hy => hisoA x hx y hy)
    (fun x hx y hy => hisoB x hx y hy) hextA hextB t s v ht hs hv hvcap hFA hFB
    (fun a ha b hb => hcrossA a ha b hb) (fun a ha b hb => hcrossB a ha b hb)
  set Q : ℝ := max (1+t^2+v) (2*s^2+2*v) * ((s+1)^2+v)/(2*v) with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; apply div_nonneg _ (by positivity)
    apply mul_nonneg (le_trans (by positivity) (le_max_left _ _)) (by positivity)
  have hc2 : c2 X ≤ ENNReal.ofReal (Real.sqrt Q) := by
    unfold c2
    exact sInf_le ⟨Real.sqrt Q, hemb, rfl⟩
  calc (c2 X)^2 ≤ (ENNReal.ofReal (Real.sqrt Q))^2 := by gcongr
    _ = ENNReal.ofReal Q := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hQ0]
