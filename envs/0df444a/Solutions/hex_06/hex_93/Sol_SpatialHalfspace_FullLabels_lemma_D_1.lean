-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.lemma_D_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:17:57.122984+00:00
-- url     : https://prove2.me/submissions/8deaaa12-9a0a-4739-a3f2-8ae52be59114

import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction
open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace
namespace D1Aux
open SpatialHalfspace.FullLabels
variable {D : ℕ}

lemma zpt_apply (e : Fin (D / 2)) (i : Bool) (k : Fin D) :
    (zpt e i) k = if k.val = 2 * e.val + i.toNat then 1 else 0 := by
  unfold zpt
  rw [PiLp.single_apply]
  congr 1
  simp [Fin.ext_iff]

lemma pp_apply (e : Fin (D / 2)) (j : Fin 3) (k : Fin D) :
    (pairPoint e j) k =
      (if j = 0 then (1/2 : ℝ) else if j = 1 then 1 else 0) * (if k.val = 2 * e.val then 1 else 0) +
      (if j = 0 then (1/2 : ℝ) else if j = 1 then 0 else 1) * (if k.val = 2 * e.val + 1 then 1 else 0) := by
  fin_cases j <;> simp [pairPoint, mid, midpoint2, zpt_apply]

lemma two_e_lt (e : Fin (D / 2)) : 2 * e.val + 1 < D := by have := e.isLt; omega

lemma pp_eq_iff (e e' : Fin (D / 2)) (j k : Fin 3) :
    pairPoint e' k = pairPoint e j ↔ e' = e ∧ k = j := by
  constructor
  · intro h
    have hc : ∀ c : Fin D, (pairPoint e' k) c = (pairPoint e j) c := fun c => by rw [h]
    have h1 := hc ⟨2 * e.val, by have := two_e_lt e; omega⟩
    have h2 := hc ⟨2 * e.val + 1, two_e_lt e⟩
    have h3 := hc ⟨2 * e'.val, by have := two_e_lt e'; omega⟩
    have h4 := hc ⟨2 * e'.val + 1, two_e_lt e'⟩
    simp only [pp_apply] at h1 h2 h3 h4
    by_cases hee : e' = e
    · subst hee
      refine ⟨rfl, ?_⟩
      fin_cases j <;> fin_cases k <;> simp at h1 h2 h3 h4 ⊢
    · exfalso
      have hv : e'.val ≠ e.val := fun hv => hee (Fin.ext hv)
      have a1 : ¬ (2 * e.val = 2 * e'.val) := by omega
      have a2 : ¬ (2 * e.val = 2 * e'.val + 1) := by omega
      have a3 : ¬ (2 * e.val + 1 = 2 * e'.val) := by omega
      have a4 : ¬ (2 * e.val + 1 = 2 * e'.val + 1) := by omega
      have a5 : ¬ (2 * e'.val = 2 * e.val) := by omega
      have a6 : ¬ (2 * e'.val = 2 * e.val + 1) := by omega
      have a7 : ¬ (2 * e'.val + 1 = 2 * e.val) := by omega
      have a8 : ¬ (2 * e'.val + 1 = 2 * e.val + 1) := by omega
      fin_cases j <;> fin_cases k <;> simp [a1, a2, a3] at h1 h2 h3 h4
  · rintro ⟨rfl, rfl⟩; rfl

lemma pp_ne_zero (e : Fin (D / 2)) (j : Fin 3) : pairPoint e j ≠ 0 := by
  intro h
  have h1 : (pairPoint e j) ⟨2 * e.val, by have := two_e_lt e; omega⟩ = (0 : Vec D) ⟨2 * e.val, by have := two_e_lt e; omega⟩ := by rw [h]
  have h2 : (pairPoint e j) ⟨2 * e.val + 1, two_e_lt e⟩ = (0 : Vec D) ⟨2 * e.val + 1, two_e_lt e⟩ := by rw [h]
  simp only [pp_apply] at h1 h2
  fin_cases j <;> simp at h1 h2


open Classical in
noncomputable def ind (A : Set (Example D)) (z : Example D) : ℝ := if z ∈ A then 1 else 0

lemma atom_real (m η : ℝ) (hm : 0 ≤ m) (h0 : 0 ≤ η) (h1 : η ≤ 1) (x : Vec D) (A : Set (Example D)) :
    (atom m x η A).toReal = m * η * ind A (x, true) + m * (1 - η) * ind A (x, false) := by
  classical
  unfold atom ind
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Measure.dirac_apply, Measure.dirac_apply,
    ENNReal.toReal_add (by simp [Set.indicator]; split_ifs <;> simp) (by simp [Set.indicator]; split_ifs <;> simp)]
  simp only [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg hm h0),
    ENNReal.toReal_ofReal (mul_nonneg hm (by linarith : (0:ℝ) ≤ 1 - η))]
  simp [Set.indicator]
  split_ifs <;> simp

lemma atom_ne_top (m η : ℝ) (x : Vec D) (A : Set (Example D)) : atom m x η A ≠ ⊤ := by
  unfold atom
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩ <;>
  · refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    exact measure_ne_top _ _

lemma zeta_pos : 0 < zeta := by unfold zeta rho alpha; norm_num
lemma alpha_pos : 0 < alpha := by unfold alpha; norm_num
lemma rho_pos : 0 < rho := by unfold rho alpha; norm_num

noncomputable def etaT (σ : Fin (D / 2) → Bool) (u : Term D) : ℝ := if u.2 then 1 / 2 else bitR (σ u.1)
noncomputable def mass (k : Fin 3) : ℝ := ![alpha, rho, rho] k

lemma etaT_bounds (σ : Fin (D / 2) → Bool) (u : Term D) : 0 ≤ etaT σ u ∧ etaT σ u ≤ 1 := by
  unfold etaT bitR; split_ifs <;> norm_num

lemma PT_real (σ : Fin (D / 2) → Bool) (u : Term D) (A : Set (Example D)) :
    (PT D σ u A).toReal = zeta * ind A (0, false) + ∑ k : Fin 3, mass k *
      (etaT σ u * ind A (pairPoint u.1 k, true) + (1 - etaT σ u) * ind A (pairPoint u.1 k, false)) := by
  obtain ⟨h0, h1⟩ := etaT_bounds σ u
  show (((atom zeta 0 0 : Measure (Example D)) + atom alpha (mid u.1) (etaT σ u) + atom rho (zpt u.1 false) (etaT σ u) +
    atom rho (zpt u.1 true) (etaT σ u)) A).toReal = _
  simp only [Measure.add_apply]
  have t := fun (m η : ℝ) (x : Vec D) => atom_ne_top m η x A
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩, t _ _ _⟩) (t _ _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩) (t _ _ _),
    ENNReal.toReal_add (t _ _ _) (t _ _ _)]
  rw [atom_real _ _ zeta_pos.le le_rfl zero_le_one, atom_real _ _ alpha_pos.le h0 h1,
    atom_real _ _ rho_pos.le h0 h1, atom_real _ _ rho_pos.le h0 h1]
  simp [Fin.sum_univ_three, mass, pairPoint]
  ring


lemma PT_ne_top (σ : Fin (D / 2) → Bool) (u : Term D) (A : Set (Example D)) : PT D σ u A ≠ ⊤ := by
  show (((atom zeta 0 0 : Measure (Example D)) + atom alpha (mid u.1) (etaT σ u) + atom rho (zpt u.1 false) (etaT σ u) +
    atom rho (zpt u.1 true) (etaT σ u)) A) ≠ ⊤
  simp only [Measure.add_apply]
  have t := fun (m η : ℝ) (x : Vec D) => atom_ne_top m η x A
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩, t _ _ _⟩, t _ _ _⟩

lemma card_term : (Fintype.card (Term D) : ℝ) = ((D / 2 : ℕ) : ℝ) * 2 := by
  simp [Fintype.card_prod]

lemma mix_real (σ : Fin (D / 2) → Bool) (A : Set (Example D)) :
    (mixture (PT D σ) A).toReal = (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * ∑ u, (PT D σ u A).toReal := by
  unfold mixture
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sum (fun u _ => PT_ne_top σ u A), ENNReal.toReal_inv, ENNReal.toReal_natCast,
    card_term]

lemma bool_key (c s : Bool) :
    (bitR s * (if c ≠ true then 1 else 0) + (1 - bitR s) * (if c ≠ false then 1 else 0)) +
    ((1 / 2 : ℝ) * (if c ≠ true then 1 else 0) + (1 - 1 / 2) * (if c ≠ false then 1 else 0)) =
      1 / 2 + bitR (decide (c ≠ s)) := by
  cases c <;> cases s <;> simp [bitR] <;> norm_num

lemma risk_eq (σ : Fin (D / 2) → Bool) (g : Vec D → Bool) :
    SpatialHalfspace.FullLabels.risk (mixture (PT D σ)) g = (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * ∑ e : Fin (D / 2),
      (2 * zeta * bitR (g 0) + ∑ k : Fin 3, mass k * (1 / 2 + bitR (decide (g (pairPoint e k) ≠ σ e)))) := by
  unfold SpatialHalfspace.FullLabels.risk
  rw [mix_real]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool, PT_real, PT_real]
  simp only [ind, Set.mem_setOf_eq, etaT, if_true, Bool.false_eq_true, if_false]
  simp only [Fin.sum_univ_three]
  rw [← bool_key (g (pairPoint e 0)) (σ e), ← bool_key (g (pairPoint e 1)) (σ e),
    ← bool_key (g (pairPoint e 2)) (σ e)]
  cases g 0 <;> simp [bitR] <;> ring


lemma sum_pick (e : Fin (D / 2)) (j : Fin 3) (f : Fin (D / 2) → Fin 3 → ℝ) :
    ∑ e' : Fin (D / 2), ∑ k : Fin 3, f e' k * (if pairPoint e' k = pairPoint e j then 1 else 0) = f e j := by
  simp_rw [pp_eq_iff]
  rw [Finset.sum_eq_single e]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · intro e' _ he; simp [he]
  · simp

lemma num_real (σ : Fin (D / 2) → Bool) (e : Fin (D / 2)) (j : Fin 3) :
    (mixture (PT D σ) {(pairPoint e j, true)}).toReal =
      (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * (mass j * (bitR (σ e) + 1 / 2)) := by
  rw [mix_real]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, PT_real, ind, Set.mem_singleton_iff, Prod.mk.injEq, and_true,
    Bool.false_eq_true, and_false, if_false, mul_zero, add_zero, etaT, if_true]
  have h0 : ¬ ((0 : Vec D) = pairPoint e j) := fun h => pp_ne_zero e j h.symm
  simp only [h0, if_false, mul_zero, zero_add]
  have := sum_pick e j (fun e' k => mass k * (1 / 2) + mass k * bitR (σ e'))
  rw [show mass j * (bitR (σ e) + 1 / 2) = mass j * (1 / 2) + mass j * bitR (σ e) by ring, ← this]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

lemma den_real (σ : Fin (D / 2) → Bool) (e : Fin (D / 2)) (j : Fin 3) :
    (mixture (PT D σ) ({pairPoint e j} ×ˢ Set.univ)).toReal =
      (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * (2 * mass j) := by
  rw [mix_real]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, PT_real, ind, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  have h0 : ¬ ((0 : Vec D) = pairPoint e j) := fun h => pp_ne_zero e j h.symm
  simp only [h0, if_false, mul_zero, zero_add]
  have := sum_pick e j (fun e' k => 2 * mass k)
  rw [← this]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

lemma mass_pos (j : Fin 3) : 0 < mass j := by
  fin_cases j <;> simp [mass, alpha_pos, rho_pos]

lemma cond_pp (σ : Fin (D / 2) → Bool) (e : Fin (D / 2)) (j : Fin 3) :
    condProbOne (mixture (PT D σ)) (pairPoint e j) = 1 / 4 + bitR (σ e) / 2 := by
  unfold condProbOne
  rw [num_real, den_real]
  have hq : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    have := e.isLt; have : 0 < D / 2 := by omega
    exact_mod_cast this
  have := mass_pos j
  field_simp
  ring

lemma cond_zero (σ : Fin (D / 2) → Bool) :
    condProbOne (mixture (PT D σ)) 0 = 0 := by
  unfold condProbOne
  rw [mix_real]
  have : ∑ u, (PT D σ u {((0 : Vec D), true)}).toReal = 0 := by
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [PT_real]
    simp [ind, pp_ne_zero]
  rw [this]; simp


noncomputable def B0 (D : ℕ) : ℝ :=
  (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * ∑ _e : Fin (D / 2), ∑ k : Fin 3, mass k * (1 / 2)

lemma bitR_nonneg (b : Bool) : 0 ≤ bitR b := by unfold bitR; split_ifs <;> norm_num

lemma risk_sub (σ : Fin (D / 2) → Bool) (g : Vec D → Bool) :
    SpatialHalfspace.FullLabels.risk (mixture (PT D σ)) g - B0 D = (((D / 2 : ℕ) : ℝ) * 2)⁻¹ *
      ∑ e : Fin (D / 2), (2 * zeta * bitR (g 0) +
        ∑ k : Fin 3, mass k * bitR (decide (g (pairPoint e k) ≠ σ e))) := by
  rw [risk_eq, B0, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

lemma risk_lb (σ : Fin (D / 2) → Bool) (g : Vec D → Bool) :
    rho / (2 * ((D / 2 : ℕ) : ℝ)) * ∑ e : Fin (D / 2), bitR (decide (g (zpt e false) ≠ σ e)) ≤
      SpatialHalfspace.FullLabels.risk (mixture (PT D σ)) g - B0 D := by
  rw [risk_sub, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have hq : (0 : ℝ) ≤ ((D / 2 : ℕ) : ℝ) := by positivity
  rw [show rho / (2 * ((D / 2 : ℕ) : ℝ)) * bitR (decide (g (zpt e false) ≠ σ e)) =
    (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * (rho * bitR (decide (g (zpt e false) ≠ σ e))) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Fin.sum_univ_three]
  have h1 : pairPoint e 1 = zpt e false := rfl
  have a := bitR_nonneg (g 0)
  have b0 := bitR_nonneg (decide (g (pairPoint e 0) ≠ σ e))
  have b2 := bitR_nonneg (decide (g (pairPoint e 2) ≠ σ e))
  have := zeta_pos; have := alpha_pos; have := rho_pos
  simp only [mass, h1] at *
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  nlinarith

lemma sum_coord (f : Fin D → ℝ) (n : ℕ) (hn : n < D) :
    ∑ k : Fin D, f k * (if k.val = n then 1 else 0) = f ⟨n, hn⟩ := by
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro k _ hk
    have : k.val ≠ n := fun h => hk (Fin.ext h)
    simp [this]
  · simp

noncomputable def wstar (σ : Fin (D / 2) → Bool) : Vec D :=
  WithLp.toLp 2 (fun k : Fin D => if h : k.val / 2 < D / 2 then (if σ ⟨k.val / 2, h⟩ then 1 else -1) else 0)

lemma wstar_pp (σ : Fin (D / 2) → Bool) (e : Fin (D / 2)) (j : Fin 3) :
    ⟪wstar σ, pairPoint e j⟫_ℝ = if σ e then 1 else -1 := by
  have h0 := two_e_lt e
  have hw0 : (wstar σ) ⟨2 * e.val, by omega⟩ = if σ e then 1 else -1 := by
    simp only [wstar, PiLp.toLp_apply]
    have : 2 * e.val / 2 = e.val := by omega
    rw [dif_pos (by simp only [this]; exact e.isLt)]
    simp only [this]
  have hw1 : (wstar σ) ⟨2 * e.val + 1, h0⟩ = if σ e then 1 else -1 := by
    simp only [wstar, PiLp.toLp_apply]
    have : (2 * e.val + 1) / 2 = e.val := by omega
    rw [dif_pos (by simp only [this]; exact e.isLt)]
    simp only [this]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  set a : ℝ := (if j = 0 then (1/2:ℝ) else if j = 1 then 1 else 0)
  set b : ℝ := (if j = 0 then (1/2:ℝ) else if j = 1 then 0 else 1)
  have hsplit : ∀ x : Fin D, (pairPoint e j).ofLp x * (wstar σ).ofLp x =
      ((wstar σ).ofLp x * a) * (if x.val = 2 * e.val then 1 else 0) +
      ((wstar σ).ofLp x * b) * (if x.val = 2 * e.val + 1 then 1 else 0) := fun x => by
    rw [pp_apply]; ring
  simp only [hsplit, Finset.sum_add_distrib]
  rw [sum_coord (fun x => (wstar σ).ofLp x * a) (2 * e.val) (by omega),
    sum_coord (fun x => (wstar σ).ofLp x * b) (2 * e.val + 1) h0]
  simp only
  rw [hw0, hw1]
  fin_cases j <;> cases σ e <;> simp [a, b] <;> norm_num

end D1Aux

open SpatialHalfspace.FullLabels D1Aux in
theorem solution (D : ℕ) (hD : 2 ≤ D) (σ : Fin (D / 2) → Bool) :
    (∀ e j, condProbOne (mixture (PT D σ)) (pairPoint e j) = 1 / 4 + bitR (σ e) / 2) ∧
    (∀ e j, decide (1 / 2 < condProbOne (mixture (PT D σ)) (pairPoint e j)) = σ e) ∧
    decide (1 / 2 < condProbOne (mixture (PT D σ)) 0) = false ∧
    (∃ h ∈ homHalfspaces D, (∀ e j, h (pairPoint e j) = σ e) ∧ h 0 = false) ∧
    ∀ g : Vec D → Bool, Measurable g →
      rho / (2 * ((D / 2 : ℕ) : ℝ)) * ∑ e : Fin (D / 2), bitR (decide (g (zpt e false) ≠ σ e)) ≤
        SpatialHalfspace.FullLabels.risk (mixture (PT D σ)) g - optRisk (mixture (PT D σ)) := by
  have hstar : ∀ e j, halfspace (wstar σ) 0 (pairPoint e j) = σ e := fun e j => by
    simp only [halfspace, wstar_pp, add_zero]
    cases σ e <;> simp
  have hstar0 : halfspace (wstar σ) 0 (0 : Vec D) = false := by simp [halfspace]
  refine ⟨cond_pp σ, ?_, ?_, ⟨halfspace (wstar σ) 0, ⟨_, rfl⟩, hstar, hstar0⟩, ?_⟩
  · intro e j; rw [cond_pp]; cases σ e <;> simp [bitR] <;> norm_num
  · rw [cond_zero]; norm_num
  · intro g _
    have hbdd : BddBelow (Set.range fun w : Vec D =>
        SpatialHalfspace.FullLabels.risk (mixture (PT D σ)) (halfspace w 0)) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact ENNReal.toReal_nonneg⟩
    have hopt : optRisk (mixture (PT D σ)) = B0 D := by
      apply le_antisymm
      · refine le_trans (ciInf_le hbdd (wstar σ)) (le_of_eq ?_)
        have := risk_sub σ (halfspace (wstar σ) 0)
        simp only [hstar, hstar0, ne_eq, not_true_eq_false, decide_false, bitR,
          Bool.false_eq_true, if_false, mul_zero, Finset.sum_const_zero, add_zero] at this
        linarith
      · refine le_ciInf fun w => ?_
        have := risk_sub σ (halfspace w 0)
        have hnn : 0 ≤ (((D / 2 : ℕ) : ℝ) * 2)⁻¹ * ∑ e : Fin (D / 2), (2 * zeta * bitR (halfspace w 0 0) +
            ∑ k : Fin 3, mass k * bitR (decide (halfspace w 0 (pairPoint e k) ≠ σ e))) := by
          apply mul_nonneg (by positivity)
          refine Finset.sum_nonneg fun e _ => add_nonneg ?_ (Finset.sum_nonneg fun k _ => ?_)
          · exact mul_nonneg (mul_nonneg (by norm_num) zeta_pos.le) (bitR_nonneg _)
          · exact mul_nonneg (mass_pos k).le (bitR_nonneg _)
        linarith
    rw [hopt]; exact risk_lb σ g
