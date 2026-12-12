-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.isPosDef_add_and_mem_psdCone
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T19:35:52.330048+00:00
-- url     : https://prove2.me/submissions/0cee3ea5-54e6-4957-afed-9b413350962b

import Mathlib

set_option autoImplicit false
noncomputable section

-- These abbreviations write the target's predicates in their unfolded form.
private abbrev IsRealForm {O X : Type} [CommRing O] [AddCommGroup X] [Module O X]
    (bar : O → O) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) : Prop :=
  (∀ x y, B x y = B y x) ∧ ∀ (a : O) x y, B (a • x) y = B x (bar a • y)

private abbrev IsPosDef {X : Type} [AddCommGroup X]
    (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → X), LinearIndependent ℤ x →
    ∀ c : Fin n → ℝ, c ≠ 0 → 0 < ∑ i, ∑ j, c i * c j * B (x i) (x j)

private abbrev IsInPsdCone {O X : Type} [CommRing O] [AddCommGroup X] [Module O X]
    (bar : O → O) (B : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) : Prop :=
  ∃ (Y : Type) (_ : AddCommGroup Y) (_ : Module O Y) (_ : Module.Projective O Y)
    (r : X →ₗ[O] Y) (D : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ), Function.Surjective r ∧
    IsRealForm bar D ∧ IsPosDef D ∧ ∀ x y, B x y = D (r x) (r y)

/-- A positive definite form is nonnegative on any finite family, including dependent families. -/
private theorem form_nonneg_on_family {Y : Type} [AddCommGroup Y]
    [Module.Finite ℤ Y] [Module.Free ℤ Y]
    (D : Y →ₗ[ℤ] Y →ₗ[ℤ] ℝ) (hD : IsPosDef D)
    {n : ℕ} (y : Fin n → Y) (c : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * D (y i) (y j) := by
  classical
  let k := Module.finrank ℤ Y
  let e : Module.Basis (Fin k) ℤ Y := Module.finBasis ℤ Y
  let a (i : Fin n) (u : Fin k) : ℝ := e.repr (y i) u
  let d (u : Fin k) : ℝ := ∑ i, c i * a i u
  have expand (i j : Fin n) : D (y i) (y j) =
      ∑ u, ∑ v, a i u * (a j v * D (e u) (e v)) := by
    conv_lhs => rw [← e.sum_repr (y i), ← e.sum_repr (y j)]
    simp only [map_sum, LinearMap.sum_apply, LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, zsmul_eq_mul, a]
    exact Finset.sum_comm
  let t (ij : Fin n × Fin n) (uv : Fin k × Fin k) : ℝ :=
    (c ij.1 * a ij.1 uv.1) * (c ij.2 * a ij.2 uv.2) * D (e uv.1) (e uv.2)
  have changeBasis : (∑ i, ∑ j, c i * c j * D (y i) (y j)) =
      ∑ u, ∑ v, d u * d v * D (e u) (e v) := by
    calc
      _ = ∑ ij, ∑ uv, t ij uv := by
        simp only [Fintype.sum_prod_type, expand, Finset.mul_sum, t]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        ring
      _ = ∑ uv, ∑ ij, t ij uv := Finset.sum_comm
      _ = _ := by
        simp only [Fintype.sum_prod_type, d, Finset.sum_mul, Finset.mul_sum, t]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_comm
  rw [changeBasis]
  by_cases hd : d = 0
  · simp [hd]
  · exact (hD _ e e.linearIndependent d hd).le

theorem solution (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O]
    (bar : O → O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X]
    (B B₀ : X →ₗ[ℤ] X →ₗ[ℤ] ℝ) (hB : IsInPsdCone bar B) (hB₀ : IsRealForm bar B₀) (h₀ : IsPosDef B₀) :
    IsPosDef (B + B₀) ∧ IsInPsdCone bar (B + B₀) := by
  obtain ⟨Y, _, _, _, r, D, hr, hDForms, hDPos, hPull⟩ := hB
  have : Module.Finite ℤ X := Module.Finite.trans O X
  have : Module.Finite ℤ Y := Module.Finite.of_surjective (r.restrictScalars ℤ) hr
  have : Module.IsTorsionFree ℤ Y := Module.IsTorsionFree.trans O
  have hBForms : IsRealForm bar B := by
    refine ⟨fun x y => ?_, fun b x y => ?_⟩
    · simpa only [hPull] using hDForms.1 (r x) (r y)
    · simpa only [hPull, map_smul] using hDForms.2 b (r x) (r y)
  have hSum : IsPosDef (B + B₀) := by
    intro n x hx c hc
    have hNonneg := form_nonneg_on_family D hDPos (fun i => r (x i)) c
    have hPos := h₀ n x hx c hc
    simpa only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib, hPull] using
      add_pos_of_nonneg_of_pos hNonneg hPos
  have hSumForms : IsRealForm bar (B + B₀) := by
    refine ⟨fun x y => ?_, fun b x y => ?_⟩
    · simp only [LinearMap.add_apply, hBForms.1 x y, hB₀.1 x y]
    · simp only [LinearMap.add_apply, hBForms.2 b x y, hB₀.2 b x y]
  exact ⟨hSum, X, inferInstance, inferInstance, inferInstance, LinearMap.id,
    B + B₀, Function.surjective_id, hSumForms, hSum, fun _ _ => rfl⟩
