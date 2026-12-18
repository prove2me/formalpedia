-- Prove2me | solution 1 for TraceFiniteness.stablyFinite_of_separating_traces
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:45:17.841703+00:00
-- url     : https://prove2.me/submissions/bae8447b-bd1c-42fc-84aa-e271f091817f

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

/-!
# Separating traces imply stable finiteness

Lean 4.33.1 with Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Run `lake env lean -DwarningAsError=true TraceFiniteness.lean`.

Each trace is complex linear and cyclic. Only nonnegativity of the real
part on squares is needed. The family jointly detects nonzero squares.
No normalization, separability or countability assumption is needed.

For XY = 1, the defect e = 1 - YX is idempotent and all amplified traces
vanish on it. Since e need not be self-adjoint, we construct a projection
p with ep = p and pe = e. Cyclicity then gives the same traces on p and e.
-/

open Finset
namespace TraceFiniteness

variable {A : Type*} [CStarAlgebra A]

/-- Convert an idempotent to a projection with the same right ideal. -/
theorem projection_of_idempotent (e : A) (he : e * e = e) :
    ∃ p : A, star p * p = p ∧ e * p = p ∧ p * e = e := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let b := e + star e - 1
  have hs : star e * star e = star e := by rw [← star_mul, he]
  have hb : star b = b := by simp [b, add_comm]
  have hbe : b * e = star e * e := by
    rw [show b = e + star e - 1 from rfl, sub_mul, add_mul, he, one_mul, add_sub_cancel_left]
  have heb : star e * b = star e * e := by
    unfold b
    rw [mul_sub, mul_add, hs, mul_one, add_sub_cancel_right]
  have hu : IsUnit b := by
    have hsq : b * b = 1 + star (e - star e) * (e - star e) := by
      rw [star_sub, star_star]
      unfold b
      calc
        _ = 1 + (star e - e) * (e - star e) + 2 • (e * e - e) +
            2 • (star e * star e - star e) := by noncomm_ring
        _ = _ := by rw [he, hs]; simp
    apply isUnit_mul_self_iff.mp
    rw [hsq]
    exact (isStrictlyPositive_one.add_nonneg (star_mul_self_nonneg _)).isUnit
  let p := e * (↑(hu.unit⁻¹) : A)
  have hpb : p * b = e := by
    have hi : (↑(hu.unit⁻¹) : A) * b = 1 := by
      simpa only [hu.unit_spec] using hu.unit.inv_mul
    rw [show p = e * (↑(hu.unit⁻¹) : A) from rfl, mul_assoc, hi, mul_one]
  have hbp : b * p = star e := by
    apply hu.mul_right_cancel
    rw [mul_assoc, hpb, hbe, heb]
  have hpe : p * e = e := by
    apply hu.mul_left_cancel
    rw [← mul_assoc, hbp, hbe]
  have hep : e * p = p := by unfold p; rw [← mul_assoc, he]
  have hsp : star p = p := by
    apply hu.mul_left_cancel
    rw [hbp, ← hpb, star_mul p b, hb]
  refine ⟨p, ?_, hep, hpe⟩
  rw [hsp]
  calc
    p * p = p * (e * p) := by rw [hep]
    _ = p := by rw [← mul_assoc, hpe, hep]

private theorem matrix_projection {n : ℕ} (e : Matrix (Fin n) (Fin n) A) (he : e * e = e) :
    ∃ p : Matrix (Fin n) (Fin n) A, star p * p = p ∧ e * p = p ∧ p * e = e := by
  let : PartialOrder A := CStarAlgebra.spectralOrder A
  let : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact projection_of_idempotent (CStarMatrix.ofMatrix e) he

variable {ι : Type*} {n : ℕ}

private noncomputable def amp (τ : A →ₗ[ℂ] ℂ) (X : Matrix (Fin n) (Fin n) A) :=
  ∑ i, τ (X i i)

private lemma cyclic_amp (τ : A →ₗ[ℂ] ℂ) (hc : ∀ a b, τ (a*b) = τ (b*a))
    (X Y : Matrix (Fin n) (Fin n) A) : amp τ (X * Y) = amp τ (Y * X) := by
  simp only [amp, Matrix.mul_apply, map_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hc _ _

private lemma detect (τ : ι → A →ₗ[ℂ] ℂ)
    (pos : ∀ t a, 0 ≤ (τ t (star a * a)).re)
    (sep : ∀ a, (∀ t, (τ t (star a * a)).re = 0) → a = 0)
    (X : Matrix (Fin n) (Fin n) A) (hz : ∀ t, amp (τ t) (star X * X) = 0) : X = 0 := by
  ext i j
  apply sep
  intro t
  have h := congrArg Complex.re (hz t)
  simp only [amp, Matrix.mul_apply, Matrix.star_apply, map_sum, Complex.re_sum,
    Complex.zero_re] at h
  have hj := (sum_eq_zero_iff_of_nonneg
    (fun _ _ => sum_nonneg fun _ _ => pos t _)).mp h j (mem_univ j)
  exact (sum_eq_zero_iff_of_nonneg (fun _ _ => pos t _)).mp hj i (mem_univ i)

/-- A family of positive traces separating squares forces every matrix
ring over A to be directly finite. -/
theorem stablyFinite (τ : ι → A →ₗ[ℂ] ℂ)
    (cyc : ∀ t a b, τ t (a * b) = τ t (b * a))
    (pos : ∀ t a, 0 ≤ (τ t (star a * a)).re)
    (sep : ∀ a, (∀ t, (τ t (star a * a)).re = 0) → a = 0) :
    IsStablyFiniteRing A := by
  constructor
  intro m
  constructor
  intro X Y h
  let e := 1 - Y * X
  have he : e * e = e := by
    have hy : e * Y = 0 := by
      unfold e
      rw [sub_mul, one_mul, mul_assoc, h, mul_one, sub_self]
    conv_lhs => rhs; unfold e
    rw [mul_sub, mul_one, ← mul_assoc, hy, zero_mul, sub_zero]
  obtain ⟨p, hsq, hep, hpe⟩ := matrix_projection e he
  have hp : p = 0 := by
    apply detect τ pos sep
    intro t
    rw [hsq, ← hep, cyclic_amp _ (cyc t), hpe]
    have htrace : amp (τ t) e = amp (τ t) (1 : Matrix (Fin m) (Fin m) A) -
        amp (τ t) (Y * X) := by
      simp only [e, amp, Matrix.sub_apply, map_sub, sum_sub_distrib]
    rw [htrace, cyclic_amp _ (cyc t) Y X, h, sub_self]
  rw [hp, zero_mul] at hpe
  exact (sub_eq_zero.mp hpe.symm).symm

/-- In particular, a single faithful positive trace suffices. -/
theorem of_faithful_trace (τ : A →ₗ[ℂ] ℂ)
    (cyc : ∀ a b, τ (a * b) = τ (b * a))
    (faithful : ∀ a, a ≠ 0 → 0 < (τ (star a * a)).re) :
    IsStablyFiniteRing A := by
  apply stablyFinite (ι := Unit) (fun _ => τ) (fun _ => cyc)
  · intro _ a
    by_cases h : a = 0
    · simp [h]
    · exact (faithful a h).le
  · intro a ha
    by_contra h
    exact (faithful a h).ne (ha ()).symm

section Consequences
variable {B : Type*} [CStarAlgebra B] (τ : B →ₗ[ℂ] ℂ)
    (cyc : ∀ a b, τ (a*b) = τ (b*a))
    (hf : ∀ a, a ≠ 0 → 0 < (τ (star a * a)).re)
include τ cyc hf
theorem reverse_matrix_inverse (n : ℕ) (X Y : Matrix (Fin n) (Fin n) B) (h : X * Y = 1) :
    Y * X = 1 := by
  let : IsStablyFiniteRing B := TraceFiniteness.of_faithful_trace τ cyc hf
  exact mul_eq_one_symm h
theorem isometry_is_unitary (v : B) (h : star v * v = 1) : v * star v = 1 := by
  let : IsStablyFiniteRing B := TraceFiniteness.of_faithful_trace τ cyc hf
  exact mul_eq_one_symm h
end Consequences

end TraceFiniteness

theorem solution {A : Type*} {ι : Type*} [CStarAlgebra A] (τ : ι → A →ₗ[ℂ] ℂ)
    (cyc : ∀ t a b, τ t (a * b) = τ t (b * a))
    (pos : ∀ t a, 0 ≤ (τ t (star a * a)).re)
    (sep : ∀ a, (∀ t, (τ t (star a * a)).re = 0) → a = 0) :
    IsStablyFiniteRing A := by
  exact TraceFiniteness.stablyFinite τ cyc pos sep
