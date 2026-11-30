-- Prove2me | solution 1 for SpatialHalfspace.FullLabels.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:03:51.368154+00:00
-- url     : https://prove2.me/submissions/a448cdda-bea7-46d1-8908-7d5d294318a5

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


noncomputable def mass (k : Fin 3) : ℝ := ![alpha, rho, rho] k

lemma mass_pos (j : Fin 3) : 0 < mass j := by
  fin_cases j <;> simp [mass, alpha_pos, rho_pos]

lemma bitR_nonneg (b : Bool) : 0 ≤ bitR b := by unfold bitR; split_ifs <;> norm_num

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

lemma feasible_of_hom (h : Vec D → Bool) (hh : h ∈ homHalfspaces D) (e : Fin (D / 2)) :
    pattern h e ∈ feasiblePatterns := by
  obtain ⟨w, rfl⟩ := hh; exact pattern_feasible w e


lemma hs_zero (w : Vec D) : halfspace w 0 (0 : Vec D) = false := by simp [halfspace]

lemma hom_zero (h : Vec D → Bool) (hh : h ∈ homHalfspaces D) : h 0 = false := by
  obtain ⟨w, rfl⟩ := hh; exact hs_zero w

noncomputable def SW (s c0 : Bool) (b : Bool × Bool × Bool) : ℝ :=
  zeta * (if c0 ≠ false then 1 else 0) + alpha * (if b.1 ≠ true then 1 else 0) +
  rho * ((if s then 0 else 1 / 2) * (if b.2.1 ≠ true then 1 else 0) +
    (1 - (if s then 0 else 1 / 2)) * (if b.2.1 ≠ false then 1 else 0)) +
  rho * ((if s then 1 / 2 else 0) * (if b.2.2 ≠ true then 1 else 0) +
    (1 - (if s then 1 / 2 else 0)) * (if b.2.2 ≠ false then 1 else 0))

lemma sw_ne_top (e : Fin (D / 2)) (s : Bool) (A : Set (Example D)) :
    switchLaw (zpt e false) (zpt e true) s A ≠ ⊤ := by
  unfold switchLaw
  simp only [Measure.add_apply]
  have t := fun (m η : ℝ) (x : Vec D) => atom_ne_top m η x A
  exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩, t _ _ _⟩, t _ _ _⟩

lemma sw_real (e : Fin (D / 2)) (s : Bool) (g : Vec D → Bool) :
    (switchLaw (zpt e false) (zpt e true) s {z | g z.1 ≠ z.2}).toReal = SW s (g 0) (pattern g e) := by
  have b0 : (0 : ℝ) ≤ (if s then 0 else 1 / 2) ∧ (if s then (0 : ℝ) else 1 / 2) ≤ 1 := by
    split_ifs <;> norm_num
  have b1 : (0 : ℝ) ≤ (if s then 1 / 2 else 0) ∧ (if s then (1 / 2 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  unfold switchLaw
  simp only [Measure.add_apply]
  have t := fun (m η : ℝ) (x : Vec D) => atom_ne_top m η x {z : Example D | g z.1 ≠ z.2}
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩, t _ _ _⟩) (t _ _ _),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨t _ _ _, t _ _ _⟩) (t _ _ _),
    ENNReal.toReal_add (t _ _ _) (t _ _ _)]
  rw [atom_real _ _ zeta_pos.le le_rfl zero_le_one, atom_real _ _ alpha_pos.le zero_le_one le_rfl,
    atom_real _ _ rho_pos.le b0.1 b0.2, atom_real _ _ rho_pos.le b1.1 b1.2]
  simp only [ind, Set.mem_setOf_eq, SW, pattern, mid]
  rcases Bool.eq_false_or_eq_true (g 0) with h0 | h0 <;>
  rcases Bool.eq_false_or_eq_true (g (midpoint2 (zpt e false) (zpt e true))) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (g (zpt e false)) with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (g (zpt e true)) with h3 | h3 <;>
  simp only [h0, h1, h2, h3] <;> cases s <;> norm_num

lemma pair_risk (e : Fin (D / 2)) (s t : Bool) (g : Vec D → Bool) :
    SpatialHalfspace.FullLabels.risk (pairSwitch e s t) g =
      (1 / 2) * (SW s (g 0) (pattern g e) + SW t (g 0) (pattern g e)) := by
  unfold SpatialHalfspace.FullLabels.risk pairSwitch switchPair
  rw [Measure.smul_apply, Measure.add_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add (sw_ne_top _ _ _) (sw_ne_top _ _ _), sw_real, sw_real]
  simp

end D1Aux

open SpatialHalfspace.FullLabels D1Aux in
theorem solution (D : ℕ) (hD : 2 ≤ D) :
    (∀ σ : Term D → Bool, mixture (PM D σ) =
        (((D / 2 : ℕ) : ℝ≥0∞)⁻¹) • ∑ e : Fin (D / 2), pairSwitch e (σ (e, false)) (σ (e, true))) ∧
    (∀ e : Fin (D / 2), ∀ h ∈ homHalfspaces D, pattern h e ∈ feasiblePatterns) ∧
    (∀ pe : Fin (D / 2) → Bool × Bool × Bool, (∀ e, pe e ∈ feasiblePatterns) →
      ∃ h ∈ homHalfspaces D, ∀ e, pattern h e = pe e) ∧
    ∀ σ : Term D → Bool, ∃ h ∈ homHalfspaces D, ∀ e : Fin (D / 2),
      SpatialHalfspace.FullLabels.risk (pairSwitch e (σ (e, false)) (σ (e, true))) h =
        optRisk (pairSwitch e (σ (e, false)) (σ (e, true))) := by
  refine ⟨?_, fun e h hh => feasible_of_hom h hh e, realize, ?_⟩
  · intro σ
    unfold mixture
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, pairSwitch, switchPair, PM]
    rw [← Finset.smul_sum, smul_smul]
    congr 1
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_two]
      rw [ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by norm_num))]
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [add_comm]
  · intro σ
    let F : Fin (D / 2) → Bool × Bool × Bool → ℝ := fun e b =>
      (1 / 2) * (SW (σ (e, false)) false b + SW (σ (e, true)) false b)
    have hne : feasiblePatterns.Nonempty := ⟨(false, false, false), by decide⟩
    choose bmin hbmem hbmin using fun e => Finset.exists_min_image feasiblePatterns (F e) hne
    obtain ⟨h, hh, hpat⟩ := realize bmin hbmem
    refine ⟨h, hh, fun e => ?_⟩
    have hrisk : ∀ g ∈ homHalfspaces D, SpatialHalfspace.FullLabels.risk
        (pairSwitch e (σ (e, false)) (σ (e, true))) g = F e (pattern g e) := fun g hg => by
      rw [pair_risk, hom_zero g hg]
    have hbdd : BddBelow (Set.range fun w : Vec D =>
        SpatialHalfspace.FullLabels.risk (pairSwitch e (σ (e, false)) (σ (e, true))) (halfspace w 0)) :=
      ⟨0, by rintro _ ⟨w, rfl⟩; exact ENNReal.toReal_nonneg⟩
    obtain ⟨w0, rfl⟩ := hh
    unfold optRisk
    apply le_antisymm
    · refine le_ciInf fun w => ?_
      rw [hrisk _ ⟨w0, rfl⟩, hrisk _ ⟨w, rfl⟩, hpat]
      exact hbmin e _ (feasible_of_hom _ ⟨w, rfl⟩ e)
    · exact ciInf_le hbdd w0
