-- Prove2me | solution 1 for DirichletBridge.isCompactOperator_of_norm_control
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:35:10.328141+00:00
-- url     : https://prove2.me/submissions/44ada91a-b3d7-4db5-82f6-102cab26f01e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
variable {V W₁ W₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
namespace DirichletBridge
theorem _root_.solution (J₁ : V →L[ℝ] W₁)
    (J₂ : V →L[ℝ] W₂) (hJ₂ : IsCompactOperator J₂)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ v, ‖J₁ v‖ ≤ C * ‖J₂ v‖) :
    IsCompactOperator J₁ := by
  classical
  let S : Set W₁ := J₁ '' closedBall (0 : V) 1
  have hTS : TotallyBounded (J₂ '' closedBall (0 : V) 1) :=
    (hJ₂.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  have hS : TotallyBounded S := by
    apply totallyBounded_of_finite_discretization
    intro ε hε
    let δ : ℝ := ε / (2 * (C + 1))
    have hden : 0 < 2 * (C + 1) := by positivity
    have hδ : 0 < δ := div_pos hε hden
    obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 hTS δ hδ
    letI : Fintype t := ht.fintype
    have hcenters : ∀ x : S, ∃ y : t, ∃ v : V,
        J₁ v = x.val ∧ dist (J₂ v) y.val < δ := by
      intro x
      obtain ⟨v, hv, heq⟩ := x.property
      have hx := hcover (show J₂ v ∈ J₂ '' closedBall (0 : V) 1 from ⟨v, hv, rfl⟩)
      simp only [mem_iUnion, mem_ball] at hx
      obtain ⟨y, hyt, hxy⟩ := hx
      exact ⟨⟨y, hyt⟩, v, heq, hxy⟩
    choose F source hvalue hF using hcenters
    refine ⟨ULift (Fin (Fintype.card t)), inferInstance,
      fun x => ⟨(Fintype.equivFin t) (F x)⟩, fun x y hxy => ?_⟩
    have hxy' : F x = F y :=
      (Fintype.equivFin t).injective (congrArg ULift.down hxy)
    have hnear : ‖J₂ (source x - source y)‖ < 2 * δ := by
      rw [map_sub, ← dist_eq_norm]
      calc dist (J₂ (source x)) (J₂ (source y)) ≤
          dist (J₂ (source x)) (F x).val +
            dist (F x).val (J₂ (source y)) := dist_triangle _ _ _
        _ < δ + δ := add_lt_add (hF x) (by
          rw [hxy', dist_comm]
          exact hF y)
        _ = 2 * δ := by ring
    have hnorm : ‖J₁ (source x - source y)‖ < ε := by
      calc ‖J₁ (source x - source y)‖ ≤ C * ‖J₂ (source x - source y)‖ :=
          hbound _
        _ ≤ (C + 1) * ‖J₂ (source x - source y)‖ := by
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (2 * δ) := mul_lt_mul_of_pos_left hnear (by linarith)
        _ = ε := by dsimp [δ]; field_simp [hden.ne']
    rw [map_sub, hvalue x, hvalue y, ← dist_eq_norm] at hnorm
    exact hnorm
  change IsCompactOperator J₁.toLinearMap
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall J₁.toLinearMap one_pos).2
  exact isCompact_iff_totallyBounded_isComplete.2
    ⟨hS.closure, isClosed_closure.isComplete⟩
end DirichletBridge
