-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:10:00.452766+00:00
-- url     : https://prove2.me/submissions/e1eacc1f-1592-4e0d-8c20-c6209c44d71e

import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction
open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace
namespace L31Aux
open SpatialHalfspace.FullLabels
variable {d : ℕ}

open Classical in
noncomputable def ind (A : Set (Example d)) (z : Example d) : ℝ := if z ∈ A then 1 else 0

lemma atom_real (m η : ℝ) (hm : 0 ≤ m) (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : Vec d) (A : Set (Example d)) :
    (atom m x η A).toReal = m * η * ind A (x, true) + m * (1 - η) * ind A (x, false) := by
  classical
  unfold atom ind
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply, Measure.dirac_apply,
    ENNReal.toReal_add (by simp [Set.indicator]; split_ifs <;> simp) (by simp [Set.indicator]; split_ifs <;> simp)]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hm h0),
    ENNReal.toReal_ofReal (mul_nonneg hm (by linarith : (0:ℝ) ≤ 1 - η))]
  simp [Set.indicator]
  split_ifs <;> simp

lemma atom_ne_top (m η : ℝ) (x : Vec d) (A : Set (Example d)) : atom m x η A ≠ ⊤ := by
  unfold atom
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;>
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact measure_ne_top _ _

lemma zeta_pos : 0 < zeta := by unfold zeta rho alpha; norm_num
lemma alpha_pos : 0 < alpha := by unfold alpha; norm_num
lemma rho_pos : 0 < rho := by unfold rho alpha; norm_num

noncomputable def SW (s c0 A B0 B1 : Bool) : ℝ :=
  zeta * (if c0 ≠ false then 1 else 0) + alpha * (if A ≠ true then 1 else 0) +
  rho * ((if s then 0 else 1 / 2) * (if B0 ≠ true then 1 else 0) +
    (1 - (if s then 0 else 1 / 2)) * (if B0 ≠ false then 1 else 0)) +
  rho * ((if s then 1 / 2 else 0) * (if B1 ≠ true then 1 else 0) +
    (1 - (if s then 1 / 2 else 0)) * (if B1 ≠ false then 1 else 0))

lemma sw_ne_top (z0 z1 : Vec d) (s : Bool) (A : Set (Example d)) : switchLaw z0 z1 s A ≠ ⊤ := by
  unfold switchLaw
  simp only [Measure.add_apply]
  have t := fun (m η : ℝ) (x : Vec d) => atom_ne_top m η x A
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩, t _ _ _⟩, t _ _ _⟩

lemma sw_real (z0 z1 : Vec d) (s : Bool) (g : Vec d → Bool) :
    (switchLaw z0 z1 s {z | g z.1 ≠ z.2}).toReal =
      SW s (g 0) (g (midpoint2 z0 z1)) (g z0) (g z1) := by
  have b0 : (0 : ℝ) ≤ (if s then 0 else 1 / 2) ∧ (if s then (0 : ℝ) else 1 / 2) ≤ 1 := by
    split_ifs <;> norm_num
  have b1 : (0 : ℝ) ≤ (if s then 1 / 2 else 0) ∧ (if s then (1 / 2 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  unfold switchLaw
  simp only [Measure.add_apply]
  have t := fun (m η : ℝ) (x : Vec d) => atom_ne_top m η x {z : Example d | g z.1 ≠ z.2}
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩, t _ _ _⟩) (t _ _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩) (t _ _ _),
    ENNReal.toReal_add (t _ _ _) (t _ _ _)]
  rw [atom_real _ _ zeta_pos.le le_rfl zero_le_one, atom_real _ _ alpha_pos.le zero_le_one le_rfl,
    atom_real _ _ rho_pos.le b0.1 b0.2, atom_real _ _ rho_pos.le b1.1 b1.2]
  simp only [ind, Set.mem_ofPred_eq, SW]
  rcases Bool.eq_false_or_eq_true (g 0) with h0 | h0 <;>
  rcases Bool.eq_false_or_eq_true (g (midpoint2 z0 z1)) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (g z0) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (g z1) with h3 | h3 <;>
  simp only [h0, h1, h2, h3] <;> cases s <;> norm_num

lemma pair_risk (z0 z1 : Vec d) (s t : Bool) (g : Vec d → Bool) :
    SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s t) g =
      (1 / 2) * (SW s (g 0) (g (midpoint2 z0 z1)) (g z0) (g z1) +
        SW t (g 0) (g (midpoint2 z0 z1)) (g z0) (g z1)) := by
  unfold SpatialHalfspace.FullLabels.risk switchPair
  rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (sw_ne_top _ _ _ _) (sw_ne_top _ _ _ _), sw_real, sw_real]
  simp

lemma hs_zero (w : Vec d) : halfspace w 0 (0 : Vec d) = false := by simp [halfspace]

lemma hs_feas (w z0 z1 : Vec d) :
    halfspace w 0 (midpoint2 z0 z1) = true →
      halfspace w 0 z0 = true ∨ halfspace w 0 z1 = true := by
  simp only [halfspace, midpoint2, add_zero, inner_smul_right, inner_add_right, decide_eq_true_eq]
  intro h
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [hc.1, hc.2]

/-- the risk of a homogeneous halfspace through its pattern -/
noncomputable def R (s t A B0 B1 : Bool) : ℝ :=
  (1 / 2) * (SW s false A B0 B1 + SW t false A B0 B1)

lemma alpha_val : alpha = 1 / 64 := rfl
lemma rho_val : rho = 1 / 16 := by unfold rho alpha; norm_num

lemma R_eq_same (s A B0 B1 : Bool) :
    R s s A B0 B1 = 2 * alpha + alpha * (1 - bitR A) + 4 * alpha * bitR (if s then B0 else B1) := by
  unfold R SW bitR
  rw [rho_val, alpha_val]
  cases s <;> cases A <;> cases B0 <;> cases B1 <;> norm_num

lemma R_eq_diff (s A B0 B1 : Bool) :
    R s (!s) A B0 B1 = 2 * alpha + alpha * (1 - bitR A) + 2 * alpha * (bitR B0 + bitR B1) := by
  unfold R SW bitR
  rw [rho_val, alpha_val]
  cases s <;> cases A <;> cases B0 <;> cases B1 <;> norm_num

noncomputable def opt (s t : Bool) : ℝ := if s = t then 2 * alpha else 3 * alpha

lemma R_ge (s t A B0 B1 : Bool) (hf : A = true → B0 = true ∨ B1 = true) :
    opt s t + alpha * bitR (decide (A ≠ Zbit s t)) ≤ R s t A B0 B1 := by
  unfold opt Zbit bitR
  rcases Bool.eq_false_or_eq_true t with ht | ht <;> subst ht <;>
  rcases Bool.eq_false_or_eq_true s with hs | hs <;> subst hs
  all_goals first
    | (rw [R_eq_same]; unfold bitR; rw [alpha_val]
       cases A <;> cases B0 <;> cases B1 <;> simp at hf ⊢ <;> norm_num)
    | (have := R_eq_diff true A B0 B1; simp only [Bool.not_true] at this; rw [this]; unfold bitR
       rw [alpha_val]; cases A <;> cases B0 <;> cases B1 <;> simp at hf ⊢ <;> norm_num)
    | (have := R_eq_diff false A B0 B1; simp only [Bool.not_false] at this; rw [this]; unfold bitR
       rw [alpha_val]; cases A <;> cases B0 <;> cases B1 <;> simp at hf ⊢ <;> norm_num)

lemma hs_risk (z0 z1 : Vec d) (s t : Bool) (w : Vec d) :
    SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s t) (halfspace w 0) =
      R s t (halfspace w 0 (midpoint2 z0 z1)) (halfspace w 0 z0) (halfspace w 0 z1) := by
  rw [pair_risk, hs_zero]; rfl

lemma opt_le (z0 z1 : Vec d) (s t : Bool) :
    opt s t ≤ optRisk (switchPair z0 z1 s t) := by
  refine le_ciInf fun w => ?_
  rw [hs_risk]
  have := R_ge s t _ _ _ (hs_feas w z0 z1)
  have : 0 ≤ alpha * bitR (decide (halfspace w 0 (midpoint2 z0 z1) ≠ Zbit s t)) := by
    unfold bitR; split_ifs <;> simp [alpha_pos.le]
  linarith

lemma bdd (z0 z1 : Vec d) (s t : Bool) : BddBelow (Set.range fun w : Vec d =>
    SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s t) (halfspace w 0)) :=
  ⟨0, by rintro _ ⟨w, rfl⟩; exact ENNReal.toReal_nonneg⟩

end L31Aux

open SpatialHalfspace.FullLabels L31Aux in
theorem solution (z0 z1 : Vec 2) (hz0 : ‖z0‖ = 1) (hz1 : ‖z1‖ = 1) (horth : ⟪z0, z1⟫_ℝ = 0) :
    (∀ s : Bool, ∀ h ∈ homHalfspaces 2,
      SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s s) h =
          2 * alpha + alpha * (1 - bitR (h (midpoint2 z0 z1))) +
            4 * alpha * bitR (if s then h z0 else h z1) ∧
        optRisk (switchPair z0 z1 s s) = 2 * alpha ∧
        SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s (!s)) h =
          2 * alpha + alpha * (1 - bitR (h (midpoint2 z0 z1))) +
            2 * alpha * (bitR (h z0) + bitR (h z1)) ∧
        optRisk (switchPair z0 z1 s (!s)) = 3 * alpha) ∧
    ∀ s t : Bool, ∀ h ∈ homHalfspaces 2,
      alpha * bitR (decide (h (midpoint2 z0 z1) ≠ Zbit s t)) ≤
        SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s t) h -
          optRisk (switchPair z0 z1 s t) := by
  have i00 : ⟪z0, z0⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hz0]; norm_num
  have i11 : ⟪z1, z1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hz1]; norm_num
  have i10 : ⟪z1, z0⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
  -- optimal values
  have opt_same : ∀ s : Bool, optRisk (switchPair z0 z1 s s) = 2 * alpha := by
    intro s
    apply le_antisymm
    · let w : Vec 2 := if s then z1 else z0
      refine le_trans (ciInf_le (bdd z0 z1 s s) w) (le_of_eq ?_)
      show SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s s) (halfspace w 0) = _
      rw [hs_risk, R_eq_same]
      cases s <;> simp [w, halfspace, midpoint2, inner_smul_right, inner_add_right, i00, i11, i10,
        horth, bitR, hz0, hz1]
    · have := opt_le z0 z1 s s; simpa [opt] using this
  have opt_diff : ∀ s : Bool, optRisk (switchPair z0 z1 s (!s)) = 3 * alpha := by
    intro s
    apply le_antisymm
    · refine le_trans (ciInf_le (bdd z0 z1 s (!s)) 0) (le_of_eq ?_)
      show SpatialHalfspace.FullLabels.risk (switchPair z0 z1 s (!s)) (halfspace 0 0) = _
      rw [hs_risk, R_eq_diff]
      simp [halfspace, bitR]; ring
    · have := opt_le z0 z1 s (!s); cases s <;> simpa [opt] using this
  refine ⟨fun s h hh => ?_, fun s t h hh => ?_⟩
  · obtain ⟨w, rfl⟩ := hh
    exact ⟨by rw [hs_risk, R_eq_same], opt_same s, by rw [hs_risk, R_eq_diff], opt_diff s⟩
  · obtain ⟨w, rfl⟩ := hh
    have hopt : optRisk (switchPair z0 z1 s t) = opt s t := by
      unfold opt
      rcases Bool.eq_false_or_eq_true t with ht | ht <;> subst ht <;>
      rcases Bool.eq_false_or_eq_true s with hs | hs <;> subst hs
      all_goals first | (simp only [if_true]; exact opt_same _) |
        (simp only [if_neg (by decide : ¬ (true = false)), if_neg (by decide : ¬ (false = true))]
         first | exact opt_diff true | exact opt_diff false)
    rw [hs_risk, hopt]
    have := R_ge s t _ _ _ (hs_feas w z0 z1)
    linarith
