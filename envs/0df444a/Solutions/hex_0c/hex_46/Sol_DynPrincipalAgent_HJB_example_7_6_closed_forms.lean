-- Prove2me | solution 1 for DynPrincipalAgent.HJB.example_7_6_closed_forms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:49:28.675926+00:00
-- url     : https://prove2.me/submissions/6dbf3d68-5841-4917-953d-7c4b1b0f05a9

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology Real
open scoped NNReal

namespace DynPrincipalAgent.HJB
namespace Q76c

lemma deriv_h' {k : ℝ} (hk : k ≠ 0) : deriv (fun α : ℝ => α ^ 2 / (2 * k)) = fun α => α / k := by
  funext α
  have h : HasDerivAt (fun α : ℝ => α ^ 2 / (2 * k)) ((2 * α) / (2 * k)) α := by
    simpa using (hasDerivAt_pow 2 α).div_const (2 * k)
  rw [h.deriv]; field_simp

/-- Example 7.6: the closed forms `I^h(θ; t, z) = θ z`, `H(θ; t, z) = θ z² / 2`, and
`I^f(θ; t, y) = −ln(−y)` for `y ≤ f(θ; t, C₀) = −e^{−C₀}`. -/
theorem closed_forms (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (R c : Bool → ℝ → ℝ) (cP : ℝ → ℝ) :
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := c, cP := cP }
    ∀ (b : Bool) (t : ℝ),
      (∀ z : ℝ, M.Ih b t z = th b * z) ∧
      (∀ z : ℝ, M.H b t z = th b * z ^ 2 / 2) ∧
      (∀ y : ℝ, y ≤ -exp (-C₀) → M.If b t y = -log (-y)) := by
  intro th M b t
  have hth : 0 < th b := by cases b <;> simp [th, h0, h1]
  have hIh : ∀ z : ℝ, M.Ih b t z = th b * z := by
    intro z
    have hd : deriv (M.h b t) = fun α => α / th b := deriv_h' hth.ne'
    have hex : ∃ a, deriv (M.h b t) a = z := ⟨th b * z, by rw [hd]; field_simp⟩
    have key := Function.invFun_eq hex
    unfold Model.Ih
    rw [hd] at key ⊢
    simp only at key
    field_simp at key
    linarith
  refine ⟨hIh, fun z => ?_, fun y hy => ?_⟩
  · unfold Model.H
    rw [hIh]
    show z * (th b * z) - (th b * z) ^ 2 / (2 * th b) = th b * z ^ 2 / 2
    field_simp; ring
  · have hy0 : 0 < -y := lt_of_lt_of_le (exp_pos _) (by linarith)
    have hmem : -log (-y) ∈ Iic C₀ := by
      rw [mem_Iic, neg_le]
      have : exp (-C₀) ≤ -y := by linarith
      calc -C₀ = log (exp (-C₀)) := (log_exp _).symm
        _ ≤ log (-y) := log_le_log (exp_pos _) this
    have hex : ∃ a : Iic M.C₀, (fun η : Iic M.C₀ => M.f b t η) a = y := by
      refine ⟨⟨-log (-y), hmem⟩, ?_⟩
      show -exp (-(-log (-y))) = y
      rw [neg_neg, exp_log hy0]; ring
    have key := Function.invFun_eq hex
    unfold Model.If
    set w := (@Function.invFun (Iic M.C₀) ℝ ⟨⟨M.C₀, mem_Iic.mpr le_rfl⟩⟩ (fun η => M.f b t η) y)
      with hw
    have key' : -exp (-(w : ℝ)) = y := key
    have hexp : exp (-(w : ℝ)) = -y := by linarith
    have := congrArg log hexp
    rw [log_exp] at this
    linarith

end Q76c
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution (C₀ Λ₀ Λ₁ : ℝ) (ρ : ℝ → ℝ) (θ₀ θ₁ : ℝ) (h0 : 0 < θ₀) (h1 : 0 < θ₁)
    (R c : Bool → ℝ → ℝ) (cP : ℝ → ℝ) :
    let th : Bool → ℝ := fun b => if b then θ₁ else θ₀
    let M : Model Bool :=
      { T := 1, C₀ := C₀, Λ₀ := Λ₀, Λ₁ := Λ₁, ρ := ρ,
        f := fun _ _ η => -exp (-η), h := fun b _ α => α ^ 2 / (2 * th b), R := R,
        c := c, cP := cP }
    ∀ (b : Bool) (t : ℝ),
      (∀ z : ℝ, M.Ih b t z = th b * z) ∧
      (∀ z : ℝ, M.H b t z = th b * z ^ 2 / 2) ∧
      (∀ y : ℝ, y ≤ -exp (-C₀) → M.If b t y = -log (-y)) :=
  DynPrincipalAgent.HJB.Q76c.closed_forms C₀ Λ₀ Λ₁ ρ θ₀ θ₁ h0 h1 R c cP
