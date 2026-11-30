-- Prove2me | solution 1 for DirichletBridge.isCompactOperator_of_quartic_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:34:53.665297+00:00
-- url     : https://prove2.me/submissions/12372671-79ae-4bf3-a2f2-043946bf6140

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_0d.hex_d8.Thm_DirichletBridge_compact_transfer_quartic_bound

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
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
namespace DirichletBridge
theorem _root_.solution (J : V →L[ℝ] W) (T : W →L[ℝ] W)
    (hT : IsCompactOperator T) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ v, ‖J v‖ ^ 4 ≤ C * (‖T (J v)‖ * ‖J v‖) * ‖v‖ ^ 2) :
    IsCompactOperator J := by
  classical
  let S : Set W := J '' closedBall (0 : V) 1
  have hTJ : IsCompactOperator (T.comp J) := hT.comp_clm J
  have hTS : TotallyBounded ((T.comp J) '' closedBall (0 : V) 1) :=
    (hTJ.isCompact_closure_image_closedBall 1).totallyBounded.subset subset_closure
  have hS : TotallyBounded S := by
    apply totallyBounded_of_finite_discretization
    intro ε hε
    let R : ℝ := 8 * (C + 1) * (‖J‖ + 1)
    have hR : 0 < R := by dsimp [R]; positivity
    let δ : ℝ := (ε ^ 4 / R) / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.1 hTS δ hδ
    letI : Fintype t := ht.fintype
    have hcenters : ∀ x : S, ∃ y : t, dist (T x.val) y.val < δ := by
      intro x
      have hxT : T x.val ∈ (T.comp J) '' closedBall (0 : V) 1 := by
        obtain ⟨v, hv, heq⟩ := x.property
        exact ⟨v, hv, congrArg T heq⟩
      have hx := hcover hxT
      simp only [mem_iUnion, mem_ball] at hx
      obtain ⟨y, hyt, hxy⟩ := hx
      exact ⟨⟨y, hyt⟩, hxy⟩
    choose F hF using hcenters
    refine ⟨t, inferInstance, F, fun x y hxy => ?_⟩
    obtain ⟨vx, hvx, hex⟩ := x.property
    obtain ⟨vy, hvy, hey⟩ := y.property
    have hvx1 : ‖vx‖ ≤ 1 := mem_closedBall_zero_iff.1 hvx
    have hvy1 : ‖vy‖ ≤ 1 := mem_closedBall_zero_iff.1 hvy
    have hv : ‖vx - vy‖ ≤ 2 :=
      (norm_sub_le vx vy).trans (by linarith)
    have hnear : ‖T (J (vx - vy))‖ < ε ^ 4 / R := by
      rw [map_sub, map_sub, hex, hey, ← dist_eq_norm]
      calc dist (T x.val) (T y.val) ≤
          dist (T x.val) (F x).val + dist (F x).val (T y.val) := dist_triangle _ _ _
        _ < δ + δ := add_lt_add (hF x) (by
          rw [hxy, dist_comm]
          exact hF y)
        _ = ε ^ 4 / R := by dsimp [δ]; ring
    have hquartic : ‖J (vx - vy)‖ ^ 4 < ε ^ 4 := by
      calc ‖J (vx - vy)‖ ^ 4 ≤ R * ‖T (J (vx - vy))‖ :=
          compact_transfer_quartic_bound J T C hC hbound _ hv
        _ < R * (ε ^ 4 / R) := mul_lt_mul_of_pos_left hnear hR
        _ = ε ^ 4 := by field_simp [hR.ne']
    have hnorm : ‖J (vx - vy)‖ < ε :=
      lt_of_pow_lt_pow_left₀ 4 hε.le hquartic
    rw [map_sub, hex, hey, ← dist_eq_norm] at hnorm
    exact hnorm
  change IsCompactOperator J.toLinearMap
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall J.toLinearMap one_pos).2
  exact isCompact_iff_totallyBounded_isComplete.2
    ⟨hS.closure, isClosed_closure.isComplete⟩
end DirichletBridge
