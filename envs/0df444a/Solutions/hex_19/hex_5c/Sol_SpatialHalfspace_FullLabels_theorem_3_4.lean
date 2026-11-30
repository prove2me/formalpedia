-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.theorem_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:12:13.477515+00:00
-- url     : https://prove2.me/submissions/a64ba32b-5af3-42ce-844e-7d592d73e242

import Definitions.hex_ed.hex_02.Def_SpatialHalfspace_FullLabels_Construction
open MeasureTheory ProbabilityTheory UnderstandingML
open scoped ENNReal InnerProductSpace
namespace L34Aux
open SpatialHalfspace.FullLabels

section G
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

end G

section P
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
lemma sum_coord (f : Fin D → ℝ) (n : ℕ) (hn : n < D) :
    ∑ k : Fin D, f k * (if k.val = n then 1 else 0) = f ⟨n, hn⟩ := by
  rw [Finset.sum_eq_single ⟨n, hn⟩]
  · simp
  · intro k _ hk
    have : k.val ≠ n := fun h => hk (Fin.ext h)
    simp [this]
  · simp

noncomputable def ca (j : Fin 3) : ℝ := if j = 0 then 1 / 2 else if j = 1 then 1 else 0
noncomputable def cb (j : Fin 3) : ℝ := if j = 0 then 1 / 2 else if j = 1 then 0 else 1

lemma inner_pp (w : Vec D) (e : Fin (D / 2)) (j : Fin 3) :
    ⟪w, pairPoint e j⟫_ℝ = ca j * w ⟨2 * e.val, by have := two_e_lt e; omega⟩ + cb j * w ⟨2 * e.val + 1, two_e_lt e⟩ := by
  have h0 := two_e_lt e
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  have hsplit : ∀ x : Fin D, (pairPoint e j).ofLp x * w.ofLp x =
      (w.ofLp x * ca j) * (if x.val = 2 * e.val then 1 else 0) +
      (w.ofLp x * cb j) * (if x.val = 2 * e.val + 1 then 1 else 0) := fun x => by
    rw [pp_apply]; simp only [ca, cb]; ring
  simp only [hsplit, Finset.sum_add_distrib]
  rw [sum_coord (fun x => w.ofLp x * ca j) (2 * e.val) (by omega),
    sum_coord (fun x => w.ofLp x * cb j) (2 * e.val + 1) h0]
  ring

lemma pattern_hs (w : Vec D) (e : Fin (D / 2)) :
    pattern (halfspace w 0) e =
      (decide (0 < (w ⟨2 * e.val, by have := two_e_lt e; omega⟩ + w ⟨2 * e.val + 1, two_e_lt e⟩) / 2),
       decide (0 < w ⟨2 * e.val, by have := two_e_lt e; omega⟩),
       decide (0 < w ⟨2 * e.val + 1, two_e_lt e⟩)) := by
  have e0 := inner_pp w e 0
  have e1 := inner_pp w e 1
  have e2 := inner_pp w e 2
  simp only [ca, cb, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide,
    show (1:Fin 3) ≠ 0 by decide, if_false, if_true] at e0 e1 e2
  norm_num at e0 e1 e2
  simp only [pattern, halfspace, add_zero]
  have : mid e = pairPoint e 0 := rfl
  have h1 : zpt e false = pairPoint e 1 := rfl
  have h2 : zpt e true = pairPoint e 2 := rfl
  rw [this, h1, h2, e0, e1, e2]
  congr 2
  ring_nf

lemma pattern_feasible (w : Vec D) (e : Fin (D / 2)) : pattern (halfspace w 0) e ∈ feasiblePatterns := by
  rw [pattern_hs]
  generalize w ⟨2 * e.val, _⟩ = x
  generalize w ⟨2 * e.val + 1, _⟩ = y
  simp only [feasiblePatterns, Finset.mem_insert, Finset.mem_singleton]
  rcases lt_or_ge 0 x with hx | hx <;> rcases lt_or_ge 0 y with hy | hy
  · have : 0 < (x + y) / 2 := by linarith
    simp [hx, hy, this]
  · by_cases h : 0 < (x + y) / 2 <;> simp [hx, not_lt.2 hy, h]
  · by_cases h : 0 < (x + y) / 2 <;> simp [hy, not_lt.2 hx, h]
  · have : ¬ 0 < (x + y) / 2 := by linarith
    simp [not_lt.2 hx, not_lt.2 hy, this]

def coef : Bool × Bool × Bool → ℝ × ℝ
  | (false, false, false) => (-1, -1)
  | (true, true, false) => (2, -1)
  | (false, true, false) => (1, -1)
  | (true, false, true) => (-1, 2)
  | (false, false, true) => (-1, 1)
  | (true, true, true) => (1, 1)
  | _ => (0, 0)

noncomputable def wreal (pe : Fin (D / 2) → Bool × Bool × Bool) : Vec D :=
  WithLp.toLp 2 (fun k : Fin D => if h : k.val / 2 < D / 2 then
    (if k.val % 2 = 0 then (coef (pe ⟨k.val / 2, h⟩)).1 else (coef (pe ⟨k.val / 2, h⟩)).2) else 0)

lemma wreal_pattern (pe : Fin (D / 2) → Bool × Bool × Bool) (hpe : ∀ e, pe e ∈ feasiblePatterns)
    (e : Fin (D / 2)) : pattern (halfspace (wreal pe) 0) e = pe e := by
  rw [pattern_hs]
  have hx : (wreal pe) ⟨2 * e.val, by have := two_e_lt e; omega⟩ = (coef (pe e)).1 := by
    simp only [wreal, PiLp.toLp_apply]
    have : 2 * e.val / 2 = e.val := by omega
    rw [dif_pos (by simp only [this]; exact e.isLt)]
    simp only [this, show 2 * e.val % 2 = 0 by omega, if_true]
  have hy : (wreal pe) ⟨2 * e.val + 1, two_e_lt e⟩ = (coef (pe e)).2 := by
    simp only [wreal, PiLp.toLp_apply]
    have : (2 * e.val + 1) / 2 = e.val := by omega
    rw [dif_pos (by simp only [this]; exact e.isLt)]
    simp only [this, show (2 * e.val + 1) % 2 ≠ 0 by omega, if_false]
  rw [hx, hy]
  have := hpe e
  simp only [feasiblePatterns, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with h | h | h | h | h | h <;> rw [h] <;> norm_num [coef]

lemma realize (pe : Fin (D / 2) → Bool × Bool × Bool) (hpe : ∀ e, pe e ∈ feasiblePatterns) :
    ∃ h ∈ homHalfspaces D, ∀ e, pattern h e = pe e :=
  ⟨halfspace (wreal pe) 0, ⟨_, rfl⟩, wreal_pattern pe hpe⟩

end P

section M
variable {D : ℕ}

lemma mix_eq (σ : Term D → Bool) : mixture (PM D σ) =
    (((D / 2 : ℕ) : ℝ≥0∞)⁻¹) • ∑ e : Fin (D / 2), pairSwitch e (σ (e, false)) (σ (e, true)) := by
  unfold mixture
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pairSwitch, switchPair, PM]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_two]
    rw [ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num))]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [add_comm]

lemma ps_ne_top (e : Fin (D / 2)) (s t : Bool) (A : Set (Example D)) : pairSwitch e s t A ≠ ⊤ := by
  unfold pairSwitch switchPair
  rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul]
  exact ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨sw_ne_top _ _ _ _, sw_ne_top _ _ _ _⟩)

lemma mix_risk (σ : Term D → Bool) (g : Vec D → Bool) :
    SpatialHalfspace.FullLabels.risk (mixture (PM D σ)) g = ((D / 2 : ℕ) : ℝ)⁻¹ *
      ∑ e, SpatialHalfspace.FullLabels.risk (pairSwitch e (σ (e, false)) (σ (e, true))) g := by
  unfold SpatialHalfspace.FullLabels.risk
  rw [mix_eq, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_sum (fun e _ => ps_ne_top _ _ _ _), ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

lemma ps_hs (e : Fin (D / 2)) (s t : Bool) (w : Vec D) :
    SpatialHalfspace.FullLabels.risk (pairSwitch e s t) (halfspace w 0) =
      R s t (halfspace w 0 (mid e)) (halfspace w 0 (zpt e false)) (halfspace w 0 (zpt e true)) :=
  hs_risk (zpt e false) (zpt e true) s t w

lemma opt_eq (s t : Bool) : opt s t = 2 * alpha + alpha * (if Zbit s t = false then 1 else 0) := by
  unfold opt Zbit; cases s <;> cases t <;> simp <;> ring

def pick (s t : Bool) : Bool × Bool × Bool :=
  if Zbit s t then (if s then (true, false, true) else (true, true, false)) else (false, false, false)

lemma pick_feas (s t : Bool) : pick s t ∈ feasiblePatterns := by
  unfold pick Zbit; cases s <;> cases t <;> decide

lemma R_pick (s t : Bool) : R s t (pick s t).1 (pick s t).2.1 (pick s t).2.2 = opt s t := by
  unfold R SW opt pick Zbit
  rw [rho_val, alpha_val]
  cases s <;> cases t <;> norm_num

lemma bitR_dec (P : Prop) [Decidable P] : bitR (decide P) = if P then 1 else 0 := by
  unfold bitR; by_cases h : P <;> simp [h]

lemma card_real {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (((Finset.univ.filter P).card : ℕ) : ℝ) = ∑ e, if P e then (1 : ℝ) else 0 := by
  rw [Finset.card_filter]; push_cast; rfl

end M

end L34Aux

open SpatialHalfspace.FullLabels L34Aux in
theorem solution (D : ℕ) (hD : 2 ≤ D) (σ : Term D → Bool) :
    optRisk (mixture (PM D σ)) =
        2 * alpha + alpha / ((D / 2 : ℕ) : ℝ) *
          ((Finset.univ.filter fun e : Fin (D / 2) => Zvec σ e = false).card : ℝ) ∧
      2 * alpha + alpha / ((D / 2 : ℕ) : ℝ) *
          ((Finset.univ.filter fun e : Fin (D / 2) => Zvec σ e = false).card : ℝ) ≤ 3 * alpha ∧
      3 * alpha = 3 / 64 ∧
      ∀ h ∈ homHalfspaces D,
        alpha / ((D / 2 : ℕ) : ℝ) * (hammingDist (fun e => h (mid e)) (Zvec σ) : ℝ) ≤
          SpatialHalfspace.FullLabels.risk (mixture (PM D σ)) h - optRisk (mixture (PM D σ)) := by
  have hq : (0 : ℝ) < ((D / 2 : ℕ) : ℝ) := by
    have : 0 < D / 2 := by omega
    exact_mod_cast this
  set q : ℝ := ((D / 2 : ℕ) : ℝ) with hqdef
  set V : ℝ := q⁻¹ * ∑ e : Fin (D / 2), opt (σ (e, false)) (σ (e, true)) with hV
  have hVeq : V = 2 * alpha + alpha / q *
      ((Finset.univ.filter fun e : Fin (D / 2) => Zvec σ e = false).card : ℝ) := by
    rw [hV, card_real]
    simp only [opt_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Zvec]
    field_simp
    simp only [← hqdef]
    congr 2
  -- lower bound for every halfspace
  have hlow : ∀ w : Vec D, V + alpha / q * (hammingDist (fun e => halfspace w 0 (mid e)) (Zvec σ) : ℝ) ≤
      SpatialHalfspace.FullLabels.risk (mixture (PM D σ)) (halfspace w 0) := by
    intro w
    rw [mix_risk, hV]
    simp only [ps_hs]
    unfold hammingDist
    rw [card_real, div_eq_inv_mul, mul_assoc, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine Finset.sum_le_sum fun e _ => ?_
    have := R_ge (σ (e, false)) (σ (e, true)) _ _ _ (hs_feas w (zpt e false) (zpt e true))
    rw [bitR_dec] at this
    simp only [Zvec]
    exact this
  -- the optimum is attained
  obtain ⟨hs, ⟨wst, rfl⟩, hpat⟩ := realize (fun e => pick (σ (e, false)) (σ (e, true)))
    (fun e => pick_feas _ _)
  have hatt : SpatialHalfspace.FullLabels.risk (mixture (PM D σ)) (halfspace wst 0) = V := by
    rw [mix_risk, hV]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ps_hs]
    have := hpat e
    simp only [pattern] at this
    rw [show halfspace wst 0 (mid e) = (pick (σ (e, false)) (σ (e, true))).1 from congrArg Prod.fst this,
      show halfspace wst 0 (zpt e false) = (pick (σ (e, false)) (σ (e, true))).2.1 from
        congrArg (fun x => x.2.1) this,
      show halfspace wst 0 (zpt e true) = (pick (σ (e, false)) (σ (e, true))).2.2 from
        congrArg (fun x => x.2.2) this, R_pick]
  have hbdd : BddBelow (Set.range fun w : Vec D =>
      SpatialHalfspace.FullLabels.risk (mixture (PM D σ)) (halfspace w 0)) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have hopt : optRisk (mixture (PM D σ)) = V := by
    apply le_antisymm
    · exact le_trans (ciInf_le hbdd wst) hatt.le
    · refine le_ciInf fun w => ?_
      have := hlow w
      have : 0 ≤ alpha / q * (hammingDist (fun e => halfspace w 0 (mid e)) (Zvec σ) : ℝ) := by
        have := alpha_pos; positivity
      linarith
  refine ⟨hopt.trans hVeq, ?_, by rw [alpha_val]; norm_num, ?_⟩
  · have hc : ((Finset.univ.filter fun e : Fin (D / 2) => Zvec σ e = false).card : ℝ) ≤ q := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (D / 2))) (fun e => Zvec σ e = false)
      rw [Finset.card_univ, Fintype.card_fin] at this
      rw [hqdef]; exact_mod_cast this
    have : alpha / q * ((Finset.univ.filter fun e : Fin (D / 2) => Zvec σ e = false).card : ℝ) ≤ alpha := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq]
      exact mul_le_mul_of_nonneg_left hc alpha_pos.le
    linarith
  · rintro h ⟨w, rfl⟩
    have := hlow w
    rw [hopt]; linarith
