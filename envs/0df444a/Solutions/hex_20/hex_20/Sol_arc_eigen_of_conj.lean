-- Prove2me | solution 1 for arc_eigen_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:35.93674+00:00
-- url     : https://prove2.me/submissions/bca6ad14-6fb4-41b5-8126-ddd16ddd6320

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_b0.hex_ca.Thm_exists_arc_eigenvectors
public import Theorems.hex_48.hex_cb.Thm_norm_apply_eq_of_mem_unitary


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {R V : E →L[ℂ] E} (hR : R ∈ unitary (E →L[ℂ] E))
    (hV : V ∈ unitary (E →L[ℂ] E))
    (hC : IsCompactOperator ((star R * star V * R - 1 : E →L[ℂ] E) : E → E)) {α : ℝ}
    (hα : α ∈ Ioo 0 (2 * π)) {m : ℕ} (w : Fin m → E)
    (hkey : ∀ cc : Fin m → ℂ, cc ≠ 0 →
      -Real.cot (α / 2) * ‖(∑ i, cc i • w i) - V (∑ i, cc i • w i)‖ ^ 2 <
        2 * (⟪∑ i, cc i • w i, V (∑ i, cc i • w i)⟫_ℂ).im) :
    ∃ (u : Fin m → E) (θ : Fin m → ℝ), Orthonormal ℂ u ∧
      (∀ i, θ i ∈ Ioo α (2 * π)) ∧ ∀ i, (star R * star V * R) (u i) = exp (θ i * I) • u i := by
  classical
  have hUu : star R * star V * R ∈ unitary (E →L[ℂ] E) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hR) (Unitary.star_mem hV)) hR
  have hRR : ∀ x, R (star R x) = x := fun x => by
    rw [← ContinuousLinearMap.mul_apply, Unitary.mul_star_self_of_mem hR,
      ContinuousLinearMap.one_apply]
  let y : Fin m → E := fun i => star R (w i)
  have hysum : ∀ cc : Fin m → ℂ, ∑ i, cc i • y i = star R (∑ i, cc i • w i) := fun cc => by
    simp only [y, map_sum, map_smul]
  have hli : LinearIndependent ℂ y := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push_neg at hne
    have hg0 : g ≠ 0 := fun h => by
      obtain ⟨i, hi⟩ := hne
      exact hi (by rw [h]; rfl)
    have h0 : ∑ i, g i • w i = 0 := by
      rw [← hRR (∑ i, g i • w i), ← hysum, hg, map_zero]
    have := hkey g hg0
    rw [h0] at this
    simp at this
  let Y := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ Y := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hYm : Module.finrank ℂ Y = m := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine exists_arc_eigenvectors hUu hC hα Y hYm ?_
  intro x hx hx0
  obtain ⟨cc, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx
  have hcc : cc ≠ 0 := fun h => hx0 (by simp [h])
  have hk' := hkey cc hcc
  rw [hysum]
  generalize ∑ i, cc i • w i = z at hk' ⊢
  simp only [ContinuousLinearMap.mul_apply, hRR]
  have h1 : ⟪star R z, star R (star V z)⟫_ℂ = conj ⟪z, V z⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      star_star, hRR, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]
  have h2 : ‖star R z - star R (star V z)‖ = ‖z - V z‖ := by
    rw [← map_sub, norm_apply_eq_of_mem_unitary (Unitary.star_mem hR),
      ← norm_apply_eq_of_mem_unitary hV, map_sub, ← ContinuousLinearMap.mul_apply,
      Unitary.mul_star_self_of_mem hV, ContinuousLinearMap.one_apply, norm_sub_rev]
  rw [h1, h2, Complex.conj_im]
  linarith
