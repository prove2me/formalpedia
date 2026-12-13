-- Prove2me | Definitions.hex_ec.hex_32.Def_USubmissionNormalizedGrid
-- name    : USubmissionNormalizedGrid
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T13:23:19.68323+00:00
-- url     : https://prove2.me/theorems/ec32d396-f598-5b67-a02b-f1d06db04657
-- title:
--   U module Submission.NormalizedGrid
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_09.hex_31.Def_USubmissionUnitDistanceGrid

/-! Normalize the entire differential grid simultaneously, before adjoining any
velocity data to the coefficient field. The radical values are unchanged. -/

namespace GridRefinement
open UnitDistanceGrid

universe u
variable {F : Type u} [Field F]

structure VelocityGrid (F : Type u) [Field F] (n m : ℕ) where
  p : Fin n → F × F
  r : Fin m → F × F
  H : Fin n → F × F
  U : Fin m → F × F
  R : Fin n → Fin m → F
  A : Fin n → F
  T : Fin m → F
  eqn : ∀ i j, SysEq (p i) (r j) (H i) (U j) (R i j) (A i) (T j)
  nz : ∀ i j, A i - T j ≠ 0

namespace VelocityGrid
variable {n m : ℕ} (G : VelocityGrid F n m)

def transform (c ω : F) (a : F × F) (hc : c ≠ 0) (b : F) : VelocityGrid F n m where
  p := G.p
  r := G.r
  H := fun i => gauge c ω a (G.p i) (G.H i)
  U := fun j => gauge c ω a (G.r j) (G.U j)
  R := G.R
  A := fun i => c * (G.A i - b)
  T := fun j => c * (G.T j - b)
  eqn := by
    intro i j
    have h := (gauge_sysEq_iff hc ω (G.R i j) (G.A i) (G.T j) a
      (G.p i) (G.r j) (G.H i) (G.U j)).mpr (G.eqn i j)
    have hshift : c * (G.A i - b) - c * (G.T j - b) = c * G.A i - c * G.T j := by ring
    unfold SysEq at h ⊢
    rwa [hshift]
  nz := by
    intro i j
    rw [← mul_sub, sub_sub_sub_cancel_right]
    exact mul_ne_zero hc (G.nz i j)

theorem normalized (a b : Fin m)
    (hv : dot (G.r b - G.r a) (G.r b - G.r a) ≠ 0) :
    ∃ G' : VelocityGrid F n m, G'.p = G.p ∧ G'.r = G.r ∧ G'.R = G.R ∧
      G'.T a = 0 ∧ G'.U a = 0 ∧ (G'.U b = 0 ∨ G'.U b = G.r b - G.r a) := by
  obtain ⟨c, ω, t, hc, ha, hb⟩ := normalization (G.r a) (G.r b) (G.U a) (G.U b) hv
  exact ⟨G.transform c ω t hc (G.T a), rfl, rfl, rfl,
    by simp [transform], ha, hb⟩

end VelocityGrid

section Derivation
variable {k : Type*} [Field k] [Algebra k F]

def velocity (D : Derivation k F F) (p : F × F) : F × F := (D p.1, D p.2)

theorem derivation_on_anchor_line (D : Derivation k F F) (a b : F × F) (s : F)
    (hv : dot (b-a) (b-a) ≠ 0) :
    gauge 1 (rotOf a b (velocity D a) (velocity D b))
      (transOf a b (velocity D a) (velocity D b))
      (a+s • (b-a)) (velocity D (a+s • (b-a))) =
      (s * tauOf a b (velocity D a) (velocity D b) + D s) • (b-a) := by
  apply collinear_parallel _ _ _ _ _ _ s (D s) hv rfl
  have h : velocity D (a+s • (b-a)) - velocity D a =
      s • (velocity D b - velocity D a) + D s • (b-a) :=
    collinear_velocity D a b s
  exact eq_add_of_sub_eq' h

theorem normalized_on_line {n m : ℕ} (D : Derivation k F F) (G : VelocityGrid F n m)
    (a b : Fin m) (s : Fin m → F) (h0 : s a = 0) (h1 : s b = 1)
    (hr : ∀ j, G.r j = G.r a + s j • (G.r b - G.r a))
    (hD : ∀ j, G.U j = velocity D (G.r j))
    (hv : dot (G.r b - G.r a) (G.r b - G.r a) ≠ 0) :
    ∃ G' : VelocityGrid F n m, ∃ μ : Fin m → F,
      G'.p = G.p ∧ G'.r = G.r ∧ G'.R = G.R ∧ G'.T a = 0 ∧
      (∀ j, G'.U j = μ j • (G.r b - G.r a)) ∧ μ a = 0 ∧ (μ b = 0 ∨ μ b = 1) := by
  classical
  let x := G.r a
  let y := G.r b
  let τ := tauOf x y (velocity D x) (velocity D y)
  let c := if τ = 0 then 1 else τ⁻¹
  have hc : c ≠ 0 := by by_cases h : τ = 0 <;> simp [c, h]
  let G' := G.transform c (rotOf x y (velocity D x) (velocity D y))
    (transOf x y (velocity D x) (velocity D y)) hc (G.T a)
  let μ := fun j => c * (s j * τ + D (s j))
  refine ⟨G', μ, rfl, rfl, rfl, by simp [G', VelocityGrid.transform], ?_, ?_, ?_⟩
  · intro j
    dsimp [G', VelocityGrid.transform]
    rw [hD j, hr j]
    have h := derivation_on_anchor_line D x y (s j) hv
    simp only [UnitDistanceGrid.gauge, one_smul] at h
    change c • (_ - _ - _ • J _) = μ j • (y-x)
    rw [h, smul_smul]
  · simp [μ, h0]
  · by_cases h : τ = 0
    · exact Or.inl (by simp [μ, h1, h])
    · exact Or.inr (by
        have hD1 : D (1 : F) = 0 := by
          have hh := D.leibniz (1 : F) (1 : F)
          simp only [mul_one] at hh
          linear_combination -hh
        simp [μ, h1, hD1, c, h])

end Derivation
end GridRefinement


