-- Prove2me | Definitions.hex_0e.hex_d2.Def_USubmissionDifferentialGrid
-- name    : USubmissionDifferentialGrid
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:15:45.724509+00:00
-- url     : https://prove2.me/theorems/0ed2e3d1-9116-5619-a54c-72df3f023a5d
-- title:
--   U module Submission.DifferentialGrid
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_ec.hex_32.Def_USubmissionNormalizedGrid
import Definitions.hex_f5.hex_da.Def_USubmissionOAIGeometryUnitDistancesDerivations

namespace GridRefinement
open UnitDistanceGrid
open OAI.UnitDistances.DifferentialSystem

universe u
variable {k F : Type u} [Field k] [CharZero k] [Field F] [Algebra k F]
variable {n m : ℕ} [NeZero n] [NeZero m]

/-- The small-height transfer supplies transcendental labels and rectangular
ratios in `k`. The size and position-genericity conditions are separate. -/
structure LabelGrid (k F : Type u) [Field k] [Field F] [Algebra k F]
    (n m : ℕ) [NeZero n] [NeZero m] where
  z : Fin n → F
  w : Fin n → F
  a : Fin m → F
  b : Fin m → F
  l : Fin n → Fin m → F
  trans : ∀ i j, Transcendental k (l i j)
  rect : ∀ i j, ∃ c : k, l i j * l 0 0 = l i 0 * l 0 j * algebraMap k F c
  dist : ∀ i j, (z i-a j)*(w i-b j) = 2-l i j-(l i j)⁻¹

namespace LabelGrid
variable (G : LabelGrid k F n m)

omit [CharZero k] in
lemma label_ne_zero (i : Fin n) (j : Fin m) : G.l i j ≠ 0 :=
  fun h => G.trans i j (h ▸ isAlgebraic_zero)

/-- Arbitrary finite dimensions, rather than the fixed 21×4 source lemma. -/
theorem exists_derivation_log :
    ∃ D : Derivation k F F, ∃ A : Fin n → F, ∃ t : Fin m → F,
      (∀ i j, D (G.l i j) ≠ 0) ∧ (∀ i j, D (G.l i j)/G.l i j = A i-t j) := by
  obtain ⟨D,hD⟩ := OAI.UnitDistances.DerivationObstruction.exists_common_derivation
    (fun ij : Fin n × Fin m => G.l ij.1 ij.2) (fun ij => G.trans ij.1 ij.2)
  let h : Fin m → F := fun j => G.l 0 0 / G.l 0 j
  refine ⟨D, (fun i => D (G.l i 0)/G.l i 0), (fun j => D (h j)/h j), (fun i j => hD (i,j)), ?_⟩
  intro i j
  obtain ⟨c,hc⟩ := G.rect i j
  have hc0 : algebraMap k F c ≠ 0 := by
    intro he
    rw [he, mul_zero] at hc
    exact mul_ne_zero (G.label_ne_zero i j) (G.label_ne_zero 0 0) hc
  apply logDerivative_factorization D (G.label_ne_zero i 0)
    (div_ne_zero (G.label_ne_zero 0 0) (G.label_ne_zero 0 j)) hc0 (D.map_algebraMap c)
  change G.l i j = G.l i 0 * (G.l 0 0 / G.l 0 j)⁻¹ * algebraMap k F c
  field_simp [G.label_ne_zero 0 0, G.label_ne_zero 0 j]
  linear_combination hc

end LabelGrid

section Coordinates
variable [CharZero F]

/-- Change from the extraction's split coordinates to Euclidean ones. -/
def euclidean (I z w : F) : F × F := ((z+w)/2, (z-w)/(2*I))

def split (I : F) (p : F × F) : F × F := (p.1+I*p.2,p.1-I*p.2)

lemma split_euclidean {I z w : F} (hI : I ≠ 0) :
    split I (euclidean I z w) = (z,w) := by
  simp only [split, euclidean, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

lemma euclidean_split (I : F) (hI : I ≠ 0) (p : F × F) :
    euclidean I (split I p).1 (split I p).2 = p := by
  apply Prod.ext <;> simp only [euclidean, split] <;> field_simp <;> ring

omit [CharZero F] in
lemma split_dot (I : F) (hI : I^2 = -1) (p q : F × F) :
    2*dot p q = (split I p).1*(split I q).2+(split I p).2*(split I q).1 := by
  simp only [dot, split]
  linear_combination (2*p.2*q.2)*hI

omit [CharZero F] in
lemma split_sub (I : F) (p q : F × F) : split I (p-q) = split I p-split I q := by
  apply Prod.ext <;> simp only [split, Prod.fst_sub, Prod.snd_sub] <;> ring

lemma euclidean_sep_norm (I : F) (hI : I^2 = -1) (a b a' b' : F) :
    dot (euclidean I a b-euclidean I a' b') (euclidean I a b-euclidean I a' b') =
      (a-a')*(b-b') := by
  have hn : I ≠ 0 := by intro hh; simp [hh] at hI
  have h := split_dot I hI (euclidean I a b-euclidean I a' b') (euclidean I a b-euclidean I a' b')
  rw [split_sub, split_euclidean hn, split_euclidean hn] at h
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  apply mul_left_cancel₀ (show (2 : F) ≠ 0 by norm_num)
  linear_combination h

omit [CharZero k] in
lemma map_euclidean (D : Derivation k F F) {I z w : F} (hI : D I = 0) :
    velocity D (euclidean I z w) = euclidean I (D z) (D w) := by
  have htwo : D (2 : F) = 0 := D.map_natCast 2
  simp [velocity, euclidean, div_eq_mul_inv, D.leibniz, D.leibniz_inv, htwo, hI]
  all_goals ring_nf
  all_goals simp

omit [CharZero k] in
lemma derivation_imaginary (D : Derivation k F F) {I : F} (hI : I^2 = -1) : D I = 0 := by
  have hn : I ≠ 0 := by intro hh; simp [hh] at hI
  have h := congrArg D hI
  have h1 : D (1 : F) = 0 := by
    have hh := D.leibniz (1 : F) (1 : F)
    simp only [mul_one] at hh
    linear_combination -hh
  simp only [pow_two, D.leibniz, smul_eq_mul, map_neg] at h
  rw [h1] at h
  have h' : (2*I)*D I = 0 := by linear_combination h
  exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero (by norm_num) hn)

/-- Construct the actual differential system; no equation or nonzero
logarithmic difference is assumed at this stage. -/
def LabelGrid.velocityGrid (G : LabelGrid k F n m) (I : F) (hI : I^2 = -1)
    (D : Derivation k F F) (A : Fin n → F) (t : Fin m → F)
    (hD : ∀ i j, D (G.l i j) ≠ 0) (hlog : ∀ i j, D (G.l i j)/G.l i j = A i-t j) :
    VelocityGrid F n m where
  p := fun i => euclidean I (G.z i) (G.w i)
  r := fun j => euclidean I (G.a j) (G.b j)
  H := fun i => velocity D (euclidean I (G.z i) (G.w i))
  U := fun j => velocity D (euclidean I (G.a j) (G.b j))
  A := A
  T := t
  R := fun i j => (G.l i j)⁻¹ - G.l i j
  eqn := by
    intro i j
    have hn : I ≠ 0 := by intro hh; simp [hh] at hI
    have h := differentiated_zw D (G.label_ne_zero i j) (G.dist i j)
    unfold SysEq
    rw [split_dot I hI, split_sub, split_sub, map_euclidean D (derivation_imaginary D hI),
      map_euclidean D (derivation_imaginary D hI)]
    simp only [split_euclidean hn, Prod.fst_sub, Prod.snd_sub]
    rw [hlog i j] at h
    linear_combination h
  nz := by
    intro i j
    rw [← hlog]
    exact div_ne_zero (hD i j) (G.label_ne_zero i j)

end Coordinates
end GridRefinement


