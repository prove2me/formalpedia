-- Prove2me | Definitions.hex_60.hex_3a.Def_RNotes_P2M_PartI_corollary_4_2_1_e
-- name    : RNotes_P2M_PartI_corollary_4_2_1_e
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-09T05:10:34.575751+00:00
-- url     : https://prove2.me/theorems/603aef7b-71fa-51d1-8a23-234c9a08fd3e
-- title:
--   Lost Notebook formalization support module P2M.PartI.corollary_4_2_1_e
-- statement:
--   Support module `RNotes.P2M.PartI.corollary_4_2_1_e` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 98 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.corollary_4_2_1_e of the rnote repository at ea7f0168.

import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_1f.hex_d5.Def_RamanujanLostNotebook_PartI_ch04_ch04V
import Mathlib
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_1_e`

Title: Sign of v coefficients in residue 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.1, p. 111, eq. (4.2.15).
Follows from: corollary_4_2_1_d's machinery (copied).
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries

noncomputable section

private def r4Low {R : Type*} [CommSemiring R] (d : ℕ)
    (f g : PowerSeries R) : Prop :=
  ∀ j ≤ d, f.coeff j = g.coeff j

private theorem r4Low_mul {R : Type*} [CommSemiring R] {d : ℕ}
    {f g u v : PowerSeries R} (h : r4Low d f g) (h' : r4Low d u v) :
    r4Low d (f*u) (g*v) := by
  intro j hj
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [h x.1 (by omega), h' x.2 (by omega)]

private theorem r4Low_prod {R : Type*} [CommSemiring R] (d : ℕ)
    (s : Finset ℕ) (f g : ℕ → PowerSeries R)
    (h : ∀ i ∈ s, r4Low d (f i) (g i)) :
    r4Low d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r4Low]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact r4Low_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def r4Stable {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : Prop :=
  ∀ i, r4Low i (f i) 1

def r4Prod {R : Type*} [CommSemiring R] (f : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun d => (∏ i ∈ Finset.range d, f i).coeff d)

theorem r4Prod_coeff {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4Stable f) (d N : ℕ) (hN : d ≤ N) :
    (r4Prod f).coeff d = (∏ i ∈ Finset.range N, f i).coeff d := by
  simp only [r4Prod, PowerSeries.coeff_mk]
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_range_succ, ih]
    let p : PowerSeries R := ∏ i ∈ Finset.range N, f i
    have hh : r4Low N (p * f N) (p * 1) :=
      r4Low_mul (fun _ _ => rfl) (hf N)
    simpa only [mul_one, p] using (hh d hN).symm

private theorem r4Prod_low {R : Type*} [CommSemiring R]
    (f : ℕ → PowerSeries R) (hf : r4Stable f) (N : ℕ) :
    r4Low N (r4Prod f) (∏ i ∈ Finset.range N, f i) :=
  fun d hd => r4Prod_coeff f hf d N hd

theorem r4Prod_mul {R : Type*} [CommSemiring R]
    (f g : ℕ → PowerSeries R) (hf : r4Stable f) (hg : r4Stable g) :
    r4Prod (fun i => f i * g i) = r4Prod f * r4Prod g := by
  ext d
  simp only [r4Prod, PowerSeries.coeff_mk, Finset.prod_mul_distrib]
  exact (r4Low_mul (r4Prod_low f hf d) (r4Prod_low g hg d) d le_rfl).symm

theorem r4Prod_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (u : ℕ → PowerSeries R) :
    PowerSeries.map f (r4Prod u) = r4Prod (fun i => PowerSeries.map f (u i)) := by
  ext d
  simp only [PowerSeries.coeff_map, r4Prod, PowerSeries.coeff_mk, ← map_prod]

def r4Neg (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then 1 - X^(i+1) else 1

def r4Geom (R : Type*) [CommRing R] (s : ℕ → Prop) (i : ℕ) : PowerSeries R := by
  classical
  exact if s (i+1) then PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)
    else 1

theorem r4Neg_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4Stable (r4Neg R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · simp [r4Neg, h, PowerSeries.coeff_X_pow, show j ≠ i+1 by omega]
  · simp [r4Neg, h]

theorem r4Geom_stable (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4Stable (r4Geom R s) := by
  classical
  intro i j hj
  by_cases h : s (i+1)
  · rw [r4Geom, if_pos h, PowerSeries.coeff_expand]
    by_cases hz : j = 0
    · simp [hz]
    · have hn : ¬ (i+1) ∣ j := by
        intro hh
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hh
        omega
      simp [hn, PowerSeries.coeff_one, hz]
  · simp [r4Geom, h]

def r4P (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4Prod (r4Neg R s)

def r4G (R : Type*) [CommRing R] (s : ℕ → Prop) : PowerSeries R :=
  r4Prod (r4Geom R s)

theorem r4PG (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4P R s * r4G R s = 1 := by
  classical
  rw [r4P, r4G, ← r4Prod_mul _ _ (r4Neg_stable R s) (r4Geom_stable R s)]
  have h : (fun i => r4Neg R s i * r4Geom R s i) = fun _ => (1 : PowerSeries R) := by
    funext i
    by_cases hi : s (i+1)
    · have hh := congrArg (PowerSeries.expand (i+1) (Nat.succ_ne_zero i))
          (PowerSeries.mk_one_mul_one_sub_eq_one R)
      rw [map_mul, map_one, map_sub, map_one, PowerSeries.expand_X] at hh
      simpa [r4Neg, r4Geom, hi, mul_comm] using hh
    · simp [r4Neg, r4Geom, hi]
  rw [h]
  ext d
  simp [r4Prod]

theorem r4P_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4P R s) = r4P S s := by
  classical
  rw [r4P, r4P, r4Prod_map]
  congr 1
  funext i
  by_cases h : s (i+1) <;> simp [r4Neg, h]

theorem r4G_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : ℕ → Prop) :
    PowerSeries.map f (r4G R s) = r4G S s := by
  classical
  rw [r4G, r4G, r4Prod_map]
  congr 1
  funext i
  ext d
  by_cases h : s (i+1)
  · simp [r4Geom, h, PowerSeries.coeff_expand, apply_ite f]
  · simp [r4Geom, h]

theorem r4P_union (R : Type*) [CommRing R] (s t : ℕ → Prop)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4P R (fun k => s k ∨ t k) = r4P R s * r4P R t := by
  classical
  rw [r4P, r4P, r4P, ← r4Prod_mul _ _ (r4Neg_stable R s) (r4Neg_stable R t)]
  congr 1
  funext i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4Neg, hs, ht]

theorem r4P_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4P R s = r4P R t := by
  classical
  unfold r4P
  congr 1
  funext i
  simp [r4Neg, h _ (by omega : 0 < i+1)]

theorem r4G_congr (R : Type*) [CommRing R] {s t : ℕ → Prop}
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4G R s = r4G R t := by
  classical
  unfold r4G
  congr 1
  funext i
  simp [r4Geom, h _ (by omega : 0 < i+1)]

theorem r4P_G_complement (R : Type*) [CommRing R] (s : ℕ → Prop) :
    r4P R s * r4G R (fun _ => True) = r4G R (fun k => ¬ s k) := by
  have h := r4P_union R s (fun k => ¬ s k) (fun k _ hk => hk.2 hk.1)
  have hall : r4P R (fun k => s k ∨ ¬ s k) = r4P R (fun _ => True) :=
    r4P_congr R (fun k _ => iff_true_intro (Classical.em (s k)))
  rw [hall] at h
  calc
    _ = (r4P R s * r4G R (fun _ => True)) *
        (r4P R (fun k => ¬ s k) * r4G R (fun k => ¬ s k)) := by rw [r4PG, mul_one]
    _ = (r4P R s * r4P R (fun k => ¬ s k)) *
        r4G R (fun _ => True) * r4G R (fun k => ¬ s k) := by ring
    _ = _ := by rw [← h, r4PG, one_mul]

private theorem r4Geom_nonneg (s : ℕ → Prop) (i d : ℕ) :
    0 ≤ (r4Geom ℤ s i).coeff d := by
  classical
  by_cases h : s (i+1)
  · simp only [r4Geom, if_pos h, PowerSeries.coeff_expand, PowerSeries.coeff_mk, Pi.one_apply]
    split_ifs <;> norm_num
  · simp only [r4Geom, if_neg h, PowerSeries.coeff_one]
    split_ifs <;> norm_num

private theorem r4Geom_zero (s : ℕ → Prop) (i : ℕ) :
    (r4Geom ℤ s i).coeff 0 = 1 := by
  classical
  by_cases h : s (i+1) <;> simp [r4Geom, h, PowerSeries.coeff_expand]

private theorem r4Geom_partial_nonneg (s : ℕ → Prop) (N d : ℕ) :
    0 ≤ (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff d := by
  induction N generalizing d with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | succ N ih =>
    rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (ih x.1) (r4Geom_nonneg s N x.2))

private theorem r4G_nonneg (s : ℕ → Prop) (d : ℕ) : 0 ≤ (r4G ℤ s).coeff d :=
  by simpa [r4G, r4Prod] using r4Geom_partial_nonneg s d d

private theorem r4Geom_partial_mono (s : ℕ → Prop) (N d : ℕ) :
    (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff d ≤
      (∏ i ∈ Finset.range (N+1), r4Geom ℤ s i).coeff d := by
  rw [Finset.prod_range_succ, PowerSeries.coeff_mul]
  have hd0 : (d, 0) ∈ Finset.HasAntidiagonal.antidiagonal d :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)
  have hh := Finset.single_le_sum
    (f := fun x : ℕ × ℕ => (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff x.1 *
      (r4Geom ℤ s N).coeff x.2)
    (fun x _ => mul_nonneg (r4Geom_partial_nonneg s N x.1) (r4Geom_nonneg s N x.2))
    hd0
  simpa [r4Geom_zero] using hh

private theorem r4G_pos (s : ℕ → Prop) (hs : s 1) (d : ℕ) : 1 ≤ (r4G ℤ s).coeff d := by
  classical
  have h : ∀ N, 1 ≤ N → 1 ≤ (∏ i ∈ Finset.range N, r4Geom ℤ s i).coeff d := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [r4Geom, hs, PowerSeries.coeff_expand]
    | succ N hN ih => exact ih.trans (r4Geom_partial_mono s N d)
  rw [r4G, r4Prod_coeff _ (r4Geom_stable ℤ s) d (d+1) (by omega)]
  exact h (d+1) (by omega)

/- Analytic realization of the stabilized denominator products. -/
private def r4Afac (s : ℕ → Prop) (q : ℂ) (i : ℕ) : ℂ := by
  classical
  exact if s (i+1) then 1-q^(i+1) else 1

def r4A (s : ℕ → Prop) (q : ℂ) : ℂ := ∏' i : ℕ, r4Afac s q i

private theorem r4A_multipliable (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1) :
    Multipliable (r4Afac s q) := by
  classical
  let u : ℕ → ℂ := fun i => if s (i+1) then -(q^(i+1)) else 0
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖
  have hsum : Summable (fun i => ‖u i‖) := by
    apply hgeom.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    by_cases hi : s (i+1)
    · simp [u, hi, norm_pow, pow_succ, mul_comm]
    · simp only [u, if_neg hi, norm_zero]
      positivity
  have hprod := multipliable_one_add_of_summable hsum
  apply hprod.congr
  intro i
  by_cases hi : s (i+1) <;> simp [r4Afac, u, hi, sub_eq_add_neg]

private theorem r4A_union (s t : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < 1)
    (h : ∀ k, 0 < k → ¬ (s k ∧ t k)) :
    r4A (fun k => s k ∨ t k) q = r4A s q * r4A t q := by
  classical
  unfold r4A
  rw [← (r4A_multipliable s q hq).tprod_mul (r4A_multipliable t q hq)]
  apply tprod_congr
  intro i
  by_cases hs : s (i+1) <;> by_cases ht : t (i+1)
  · exact False.elim (h _ (by omega) ⟨hs,ht⟩)
  all_goals simp [r4Afac, hs, ht]

def r4Eval (p : PowerSeries ℂ) (q z : ℂ) : Prop :=
  HasSum (fun d : ℕ => p.coeff d * q^d) z

private theorem r4Eval_mul {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4Eval p q z) (hr : r4Eval r q w) : r4Eval (p*r) q (z*w) :=
  RNotes.PartIII.Chapter06.Entry_6_4_3_Period.hasSum_coeff_mul643 p r q z w hp hr

private theorem r4Eval_add {p r : PowerSeries ℂ} {q z w : ℂ}
    (hp : r4Eval p q z) (hr : r4Eval r q w) : r4Eval (p+r) q (z+w) := by
  unfold r4Eval at hp hr ⊢
  refine (hp.add hr).congr_fun ?_
  intro i
  simp [add_mul]

private theorem r4Eval_expand (p : PowerSeries ℂ) (q z : ℂ) (h : r4Eval p (q^5) z) :
    r4Eval (PowerSeries.expand 5 (by norm_num) p) q z := by
  let e : ℕ → ℕ := fun i => 5*i
  have he : Function.Injective e := by intro i j hij; dsimp [e] at hij; omega
  let f : ℕ → ℂ := fun i => p.coeff i * (q^5)^i
  have hf : HasSum f z := h
  have hs : HasSum (Function.extend e f 0) z := (hasSum_extend_zero he).2 hf
  unfold r4Eval
  apply hs.congr_fun
  intro i
  rw [PowerSeries.coeff_expand]
  by_cases hi : 5 ∣ i
  · obtain ⟨k,rfl⟩ := hi
    rw [if_pos (dvd_mul_right 5 k), Nat.mul_div_cancel_left _ (by decide : 0 < 5),
      show 5*k = e k by rfl, he.extend_apply]
    simp [f, e, pow_mul]
  · rw [if_neg hi, zero_mul]
    have hnr : i ∉ Set.range e := by
      rintro ⟨k,rfl⟩
      exact hi (dvd_mul_right 5 k)
    rw [Function.extend_apply' _ _ _ hnr] <;> rfl

theorem r4Eval_unique (p r : PowerSeries ℂ) (f : ℂ → ℂ)
    (hp : ∀ q, ‖q‖ < (1/16 : ℝ) → r4Eval p q (f q))
    (hr : ∀ q, ‖q‖ < (1/16 : ℝ) → r4Eval r q (f q)) : p = r := by
  let ρ : NNReal := ⟨(1/32 : ℝ), by norm_num⟩
  have hρ : (ρ : ℝ) < (1/16 : ℝ) := by
    change (1/32 : ℝ) < 1/16
    norm_num
  have hρpos : 0 < ρ := by
    change (0 : ℝ) < 1/32
    norm_num
  have habs : ‖((ρ : ℝ) : ℂ)‖ = (ρ : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ρ.coe_nonneg]
  have aux (u : PowerSeries ℂ) (hu : ∀ q, ‖q‖ < (1/16 : ℝ) → r4Eval u q (f q)) :
      HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (fun d => u.coeff d))
        0 (ρ : ENNReal) := by
    refine ⟨?_, ENNReal.coe_pos.mpr hρpos, ?_⟩
    · apply FormalMultilinearSeries.le_radius_of_summable_norm
      have h : HasSum (fun d : ℕ => u.coeff d * ((ρ : ℝ) : ℂ)^d)
          (f ((ρ : ℝ) : ℂ)) := hu _ (by rw [habs]; exact hρ)
      have hn : Summable (fun d : ℕ => ‖u.coeff d * ((ρ : ℝ) : ℂ)^d‖) :=
        summable_norm_iff.mpr h.summable
      simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, habs] using hn
    · intro y hy
      have hy' : ‖y‖ < (ρ : ℝ) := by
        simpa only [Metric.eball_coe, Metric.mem_ball, dist_zero_right] using hy
      simpa only [r4Eval, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
        using hu y (hy'.trans hρ)
  have hh := (aux p hp).hasFPowerSeriesAt.eq_formalMultilinearSeries
    (aux r hr).hasFPowerSeriesAt
  apply PowerSeries.ext
  intro d
  have h := congrArg (fun v : FormalMultilinearSeries ℂ ℂ ℂ => v.coeff d) hh
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using h

open RNotesQseries.Pending.JTPFormalPSPentagonal

theorem r4P_partial_bound (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4Neg ℂ s i).coeff d‖ ≤ (8 : ℝ)^N := by
  classical
  induction N generalizing d with
  | zero => by_cases hd : d=0 <;> simp [hd]
  | succ N ih =>
    rw [Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := norm_coeff_mul_apFactorPS_complex_le
          (∏ i ∈ Finset.range N, r4Neg ℂ s i) ((8 : ℝ)^N)
          (by positivity) ih d (N+1) 0 0
      calc
        _ ≤ 2 * (8 : ℝ)^N := by simpa [r4Neg, h, apFactorPS] using hh
        _ ≤ (8 : ℝ)^(N+1) := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 8) N]
    · simp only [r4Neg, if_neg h, mul_one]
      exact (ih d).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (by omega))

theorem r4P_partial_bound_uniform (s : ℕ → Prop) (N d : ℕ) :
    ‖(∏ i ∈ Finset.range N, r4Neg ℂ s i).coeff d‖ ≤ (8 : ℝ)^(d+1) := by
  by_cases h : N ≤ d+1
  · exact (r4P_partial_bound s N d).trans (pow_le_pow_right₀ (by norm_num) h)
  · have hh := r4Prod_coeff (r4Neg ℂ s) (r4Neg_stable ℂ s) d N (by omega)
    have hh' := r4Prod_coeff (r4Neg ℂ s) (r4Neg_stable ℂ s) d (d+1) (by omega)
    rw [← hh, hh']
    exact r4P_partial_bound s (d+1) d

theorem r4P_partial_eval (s : ℕ → Prop) (q : ℂ) (N : ℕ) :
    r4Eval (∏ i ∈ Finset.range N, r4Neg ℂ s i) q (∏ i ∈ Finset.range N, r4Afac s q i) := by
  classical
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    unfold r4Eval
    apply (hasSum_ite_eq 0 (1 : ℂ)).congr_fun
    intro d
    by_cases hd : d = 0 <;> simp [PowerSeries.coeff_one, hd]
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    by_cases h : s (N+1)
    · have hh := hasSum_coeff_mul_apFactorPS_complex
          (∏ i ∈ Finset.range N, r4Neg ℂ s i) q
          (∏ i ∈ Finset.range N, r4Afac s q i) (N+1) 0 0 ih
      simpa [r4Eval, r4Neg, r4Afac, h, apFactorPS] using hh
    · simpa [r4Neg, r4Afac, h] using ih

theorem r4P_eval (s : ℕ → Prop) (q : ℂ) (hq : ‖q‖ < (1/16 : ℝ)) :
    r4Eval (r4P ℂ s) q (r4A s q) := by
  let f : ℕ → ℕ → ℂ := fun N d => (∏ i ∈ Finset.range N, r4Neg ℂ s i).coeff d*q^d
  let g : ℕ → ℂ := fun d => (r4P ℂ s).coeff d*q^d
  let bound : ℕ → ℝ := fun d => (8 : ℝ)^(d+1)*‖q‖^d
  have hb : Summable bound := summable_pentagonalProduct_bound_of_norm_lt_one_sixteenth hq
  have hab : ∀ d, Tendsto (fun N => f N d) atTop (𝓝 (g d)) := by
    intro d
    apply tendsto_nhds_of_eventually_eq
    refine Filter.eventually_atTop.mpr ⟨d, ?_⟩
    intro N hN
    dsimp [f,g,r4P]
    rw [r4Prod_coeff _ (r4Neg_stable ℂ s) d N hN]
  have hbound : ∀ᶠ N in atTop, ∀ d, ‖f N d‖ ≤ bound d :=
    Filter.Eventually.of_forall fun N d => by
      dsimp [f,bound]
      rw [norm_mul,norm_pow]
      gcongr
      exact r4P_partial_bound_uniform s N d
  have ht := tendsto_tsum_of_dominated_convergence hb hab hbound
  have hfinite : ∀ N, (∑' d, f N d) = ∏ i ∈ Finset.range N, r4Afac s q i :=
    fun N => (r4P_partial_eval s q N).tsum_eq
  have ha : Tendsto (fun N => ∑' d, f N d) atTop (𝓝 (r4A s q)) :=
    Filter.Tendsto.congr (fun N => (hfinite N).symm)
      (r4A_multipliable s q (by linarith : ‖q‖ < 1)).tendsto_prod_tprod_nat
  have heq := tendsto_nhds_unique ht ha
  have hg : Summable g := by
    apply hb.of_norm_bounded
    intro d
    dsimp [g,bound,r4P]
    rw [r4Prod_coeff _ (r4Neg_stable ℂ s) d d le_rfl, norm_mul, norm_pow]
    gcongr
    exact r4P_partial_bound_uniform s d d
  simpa only [r4Eval, ← heq, g] using hg.hasSum

def r4AP (a m k : ℕ) : Prop := ∃ i : ℕ, k = a+m*i
def r4Triple (a b m k : ℕ) : Prop := r4AP a m k ∨ r4AP b m k ∨ r4AP m m k

theorem r4A_ap (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (q : ℂ) :
    r4A (r4AP a m) q = RNotes.qPochhammerInfinity (q^a) (q^m) := by
  classical
  let e : ℕ → ℕ := fun i => a-1+m*i
  have he : Function.Injective e := by
    intro i j h
    dsimp [e] at h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  have hh : Function.mulSupport (r4Afac (r4AP a m) q) ⊆ Set.range e := by
    intro i hi
    have h : r4AP a m (i+1) := by
      by_contra h
      exact hi (by simp [r4Afac,h])
    rcases h with ⟨j,hj⟩
    exact ⟨j,by dsimp [e]; omega⟩
  rw [r4A, ← he.tprod_eq hh, RNotes.qPochhammerInfinity]
  apply tprod_congr
  intro i
  have hidx : e i+1 = a+m*i := by dsimp [e]; omega
  have hmem : r4AP a m (e i+1) := ⟨i,hidx⟩
  rw [r4Afac, if_pos hmem, hidx] <;>
    simp [RNotes.qPochhammerFactor,pow_add,pow_mul]

theorem r4AP_mod (a m k : ℕ) (ha : 0 < a) (hm : a ≤ m) (hk : 0 < k) :
    r4AP a m k ↔ k % m = a % m := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨i,rfl⟩
    simp [Nat.add_mod]
  · intro h
    have hdiv := Nat.mod_add_div k m
    by_cases ham : a=m
    · subst a
      rw [Nat.mod_self] at h
      have hq : 0 < k/m := by
        apply Nat.pos_of_ne_zero
        intro hz
        rw [h,hz,mul_zero,zero_add] at hdiv
        exact (ne_of_gt hk) hdiv.symm
      refine ⟨k/m-1, ?_⟩
      have hh : k/m = (k/m-1)+1 :=
        (Nat.sub_add_cancel (Nat.succ_le_of_lt hq)).symm
      calc
        k = m*(k/m) := by rw [h, zero_add] at hdiv; exact hdiv.symm
        _ = m+m*(k/m-1) := by
          calc
            m*(k/m) = m*((k/m-1)+1) :=
              congrArg (fun x : ℕ => m*x) hh
            _ = _ := by ring
    · have ha' : a < m := by omega
      rw [Nat.mod_eq_of_lt ha'] at h
      rw [h] at hdiv
      exact ⟨k/m, hdiv.symm⟩

theorem r4Triple_disjoint (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (ha' : a < m) (hb' : b < m) (hab : a ≠ b) :
    (∀ k, 0 < k → ¬ (r4AP a m k ∧ (r4AP b m k ∨ r4AP m m k))) ∧
    (∀ k, 0 < k → ¬ (r4AP b m k ∧ r4AP m m k)) := by
  constructor
  · intro k hk h
    rw [r4AP_mod a m k ha ha'.le hk, Nat.mod_eq_of_lt ha'] at h
    rcases h with ⟨h, hh | hh⟩
    · rw [r4AP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb'] at hh
      omega
    · rw [r4AP_mod m m k (by omega) le_rfl hk, Nat.mod_self] at hh
      omega
  · intro k hk h
    rw [r4AP_mod b m k hb hb'.le hk, Nat.mod_eq_of_lt hb',
      r4AP_mod m m k (by omega) le_rfl hk,Nat.mod_self] at h
    omega

theorem r4A_triple (a b m : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b=m) (hab : a≠b) (q : ℂ) (hq : ‖q‖ < 1) :
    r4A (r4Triple a b m) q = RNotes.ramanujanTheta (-(q^a)) (-(q^b)) := by
  have h := r4Triple_disjoint a b m ha hb (by omega) (by omega) hab
  unfold r4Triple
  rw [r4A_union _ _ q hq h.1, r4A_union _ _ q hq h.2,
    r4A_ap a m ha (by omega), r4A_ap b m hb (by omega), r4A_ap m m (by omega) (by omega)]
  by_cases hz : q=0
  · subst q
    simp [show a≠0 by omega,show b≠0 by omega,show m≠0 by omega,
      RNotes.qPochhammerInfinity,RNotes.qPochhammerFactor,RNotes.ramanujanTheta_right_zero]
  · have hp : (-(q^a)) * (-(q^b)) = q^m := by rw [neg_mul_neg, ← pow_add, hs]
    have hnorm : ‖(-(q^a)) * (-(q^b))‖<1 := by
      rw [hp,norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [RNotes.ramanujanTheta_eq_thetaProduct _ _
      (neg_ne_zero.mpr (pow_ne_zero a hz)) (neg_ne_zero.mpr (pow_ne_zero b hz)) hnorm,
      RNotes.ramanujanThetaProduct,hp]
    simp only [neg_neg]
    ring

theorem r4A_congr {s t : ℕ → Prop} (q : ℂ)
    (h : ∀ k, 0 < k → (s k ↔ t k)) : r4A s q = r4A t q := by
  classical
  apply tprod_congr
  intro i
  have hi : s (i+1) ↔ t (i+1) := h (i+1) (Nat.succ_pos i)
  simp [r4Afac, hi]

def r4D (k : ℕ) : Prop := k%5=1 ∨ k%5=4
def r4N (k : ℕ) : Prop := k%5=2 ∨ k%5=3
def r4Five (k : ℕ) : Prop := k%5=0
def r4C (R : Type*) [CommRing R] : PowerSeries R := r4P R r4N * r4G R r4D

theorem r4A_all (q : ℂ) : r4A (fun _ => True) q = RNotes.eulerFunction q := by
  unfold r4A RNotes.eulerFunction RNotes.qPochhammerInfinity
  apply tprod_congr
  intro i
  simp [r4Afac,RNotes.qPochhammerFactor,pow_succ,mul_comm]

theorem r4A_five (q : ℂ) : r4A r4Five q = RNotes.eulerFunction (q^5) := by
  calc
    _ = r4A (r4AP 5 5) q := by
      apply r4A_congr
      intro k hk
      rw [r4AP_mod 5 5 k (by decide) (by decide) hk]
      simp [r4Five]
    _ = _ := r4A_ap 5 5 (by decide) (by decide) q

theorem r4P_five_expand :
    r4P ℂ r4Five = PowerSeries.expand 5 (by norm_num) (r4P ℂ (fun _ => True)) := by
  apply r4Eval_unique _ _ (fun q => RNotes.eulerFunction (q^5))
  · intro q hq
    simpa only [r4A_five] using r4P_eval r4Five q hq
  · intro q hq
    have hq' : ‖q^5‖ < (1/16 : ℝ) := by
      rw [norm_pow]
      have hp : ‖q‖^4 ≤ 1 := by
        exact pow_le_one₀ (norm_nonneg q) (by linarith)
      rw [show (5:ℕ)=4+1 by decide,pow_add,pow_one]
      have hh := mul_le_mul_of_nonneg_right hp (norm_nonneg q)
      linarith
    apply r4Eval_expand
    simpa only [r4A_all] using r4P_eval (fun _ => True) (q^5) hq'

/- Bilateral theta coefficients and the two exact five-sections. -/
def r4E (a b c : ℕ) (k : ℤ) : ℕ :=
  c + a*RNotes.thetaForwardExponent k + b*RNotes.thetaBackwardExponent k

theorem r4E2 (a b c : ℕ) (k : ℤ) :
    2*(r4E a b c k : ℤ) = ((a:ℤ)+b)*k*k+((a:ℤ)-b)*k+2*c := by
  simp only [r4E,Nat.cast_add,Nat.cast_mul,RNotes.thetaForwardExponent_cast,
    RNotes.thetaBackwardExponent_cast]
  calc
    _ = 2*(c:ℤ) + (a:ℤ)*(2*RNotes.thetaForwardInteger k) +
        (b:ℤ)*(2*RNotes.thetaBackwardInteger k) := by ring
    _ = _ := by rw [RNotes.two_mul_thetaForwardInteger,RNotes.two_mul_thetaBackwardInteger]; ring

private theorem r4sign (k : ℤ) :
    (-1:ℂ)^(RNotes.thetaForwardExponent k+RNotes.thetaBackwardExponent k) = (-1:ℂ)^k := by
  rw [← zpow_natCast,Nat.cast_add,RNotes.thetaForwardExponent_cast,RNotes.thetaBackwardExponent_cast]
  have h : RNotes.thetaForwardInteger k+RNotes.thetaBackwardInteger k =
      k+2*RNotes.thetaBackwardInteger k := by
    have := RNotes.thetaForwardInteger_sub_backwardInteger k
    omega
  rw [h,zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
  norm_num

def r4T (a b c : ℕ) : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk (fun d => ∑' k : ℤ, if r4E a b c k=d then (-1:ℂ)^k else 0)

theorem r4T_eval (a b c : ℕ) (ha : 0<a) (hb : 0<b)
    (q : ℂ) (hq : ‖q‖<1) :
    r4Eval (r4T a b c) q (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
  classical
  have hn : ‖(-(q^a)) * (-(q^b))‖<1 := by
    rw [neg_mul_neg, ← pow_add,norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hs := RNotes.thetaSummable_of_norm_mul_lt_one _ _ hn
  unfold RNotes.ThetaSummable at hs
  have hh := hs.hasSum.mul_left (q^c)
  have ht : HasSum (fun k : ℤ => (-1:ℂ)^k*q^(r4E a b c k))
      (q^c*RNotes.ramanujanTheta (-(q^a)) (-(q^b))) := by
    refine hh.congr_fun ?_
    intro k
    have hA : -(q^a) = (-1 : ℂ) * q^a := by ring
    have hB : -(q^b) = (-1 : ℂ) * q^b := by ring
    rw [RNotes.ramanujanThetaTerm,r4E,hA,hB]
    simp only [mul_pow,pow_add,pow_mul]
    rw [← r4sign k,pow_add]
    ring
  refine (ht.tsum_fiberwise (r4E a b c)).congr_fun ?_
  intro d
  rw [tsum_subtype (r4E a b c ⁻¹' ({d} : Set ℕ))
    (fun k : ℤ => (-1:ℂ)^k * q^(r4E a b c k))]
  simp only [r4T,PowerSeries.coeff_mk,← tsum_mul_right]
  apply tsum_congr
  intro k
  by_cases hk : r4E a b c k=d
  · have hm : k ∈ r4E a b c ⁻¹' ({d} : Set ℕ) := by simpa using hk
    rw [if_pos hk, Set.indicator_of_mem hm, hk]
  · have hm : k ∉ r4E a b c ⁻¹' ({d} : Set ℕ) := by simpa using hk
    rw [if_neg hk, zero_mul, Set.indicator_of_notMem hm]

def r4Section (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => p.coeff (5*n))

private theorem r4Section_add (p q : PowerSeries ℂ) :
    r4Section (p+q) = r4Section p + r4Section q := by
  ext d
  simp [r4Section]

private theorem r4Section_mul_expand (p q : PowerSeries ℂ) :
    r4Section (p * PowerSeries.expand 5 (by norm_num) q) = r4Section p * q := by
  ext d
  have h := RNotesQseries.PartIV.Ch19.coeff_mul_expand_of_lt ℂ 5 (by norm_num) p q d 0 (by norm_num)
  rw [add_zero] at h
  rw [r4Section,PowerSeries.coeff_mk,h,mul_comm (r4Section p) q,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [r4Section,PowerSeries.coeff_mk,add_zero,mul_comm]

private theorem r4Section_theta (a b c A B C : ℕ) (r : ℤ)
    (hexp : ∀ k : ℤ, r4E a b c (5*k+r) = 5*r4E A B C k)
    (hres : ∀ k : ℤ, 5 ∣ r4E a b c k → ∃ j : ℤ, k=5*j+r)
    (hsgn : ∀ k : ℤ, (-1:ℂ)^(5*k+r) = (-1:ℂ)^k) :
    r4Section (r4T a b c) = r4T A B C := by
  classical
  ext n
  simp only [r4Section,r4T,PowerSeries.coeff_mk]
  let e : ℤ → ℤ := fun k => 5*k+r
  let f : ℤ → ℂ := fun k => if r4E a b c k=5*n then (-1:ℂ)^k else 0
  have he : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hsup : Function.support f ⊆ Set.range e := by
    intro k hk
    have hh : r4E a b c k=5*n := by
      by_contra hn
      exact hk (by simp [f,hn])
    obtain ⟨j,hj⟩ := hres k ⟨n,hh⟩
    exact ⟨j,hj.symm⟩
  change (∑' k, f k) = _
  rw [← he.tsum_eq hsup]
  apply tsum_congr
  intro k
  by_cases hh : r4E A B C k = n
  · simp [f,e,hexp,hsgn,hh]
  · have hn : 5*r4E A B C k ≠ 5*n := by omega
    simp [f,e,hexp,hsgn,hh,hn]

private theorem r4Section_T1 : r4Section (r4T 7 8 0) = r4T 37 38 0 := by
  apply r4Section_theta _ _ _ _ _ _ 0
  · intro k
    have h1 := r4E2 7 8 0 (5*k+0)
    have h2 := r4E2 37 38 0 k
    norm_num at h1 h2
    have he : (r4E 7 8 0 (5*k+0) : ℤ)=5*(r4E 37 38 0 k : ℤ) := by
      simp only [add_zero] at *
      nlinarith only [h1,h2]
    exact_mod_cast he
  · intro k hk
    obtain ⟨j,hj⟩ := hk
    have hh := r4E2 7 8 0 k
    rw [hj] at hh
    norm_num at hh
    refine ⟨3*(k*k)-2*j, ?_⟩
    nlinarith only [hh]
  · intro k
    rw [add_zero,zpow_mul]
    norm_num

private theorem r4Section_T2 : r4Section (r4T 2 13 1) = r4T 62 13 4 := by
  apply r4Section_theta _ _ _ _ _ _ 2
  · intro k
    have h1 := r4E2 2 13 1 (5*k+2)
    have h2 := r4E2 62 13 4 k
    norm_num at h1 h2
    have he : (r4E 2 13 1 (5*k+2) : ℤ)=5*(r4E 62 13 4 k : ℤ) := by nlinarith only [h1,h2]
    exact_mod_cast he
  · intro k hk
    obtain ⟨j,hj⟩ := hk
    have hh := r4E2 2 13 1 k
    rw [hj] at hh
    norm_num at hh
    refine ⟨3*(k*k)-2*k-2*j, ?_⟩
    nlinarith only [hh]
  · intro k
    rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
    norm_num

theorem r4T_shift (a b c : ℕ) :
    r4T a b c = X^c * r4T a b 0 := by
  classical
  ext d
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hd : c≤d
  · rw [if_pos hd]
    simp only [r4T,PowerSeries.coeff_mk]
    apply tsum_congr
    intro k
    have hh : r4E a b c k=d ↔ r4E a b 0 k=d-c := by unfold r4E; omega
    simp only [hh]
  · rw [if_neg hd]
    simp only [r4T,PowerSeries.coeff_mk]
    have hh : ∀ k : ℤ, r4E a b c k ≠ d := by
      intro k
      unfold r4E
      omega
    simp [hh]

theorem r4T_triple (a b m : ℕ) (ha : 0<a) (hb : 0<b)
    (hm : a+b=m) (hab : a≠b) : r4T a b 0 = r4P ℂ (r4Triple a b m) := by
  apply r4Eval_unique _ _ (fun q => RNotes.ramanujanTheta (-(q^a)) (-(q^b)))
  · intro q hq
    simpa using r4T_eval a b 0 ha hb q (by linarith : ‖q‖<1)
  · intro q hq
    simpa only [r4A_triple a b m ha hb hm hab q (by linarith : ‖q‖<1)] using
      r4P_eval (r4Triple a b m) q hq

private theorem r4A_D (q : ℂ) (hq : ‖q‖<1) :
    r4A r4D q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-q) (-(q^4)) := by
  rw [← r4A_five, ← r4A_union r4D r4Five q hq (by intro k hk; simp [r4D,r4Five]; omega)]
  have h : r4A (fun k => r4D k ∨ r4Five k) q = r4A (r4Triple 1 4 5) q := by
    apply r4A_congr
    intro k hk
    unfold r4Triple r4D r4Five
    rw [r4AP_mod 1 5 k (by decide) (by decide) hk,
      r4AP_mod 4 5 k (by decide) (by decide) hk,
      r4AP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4A_triple 1 4 5 (by decide) (by decide) (by decide) (by decide) q hq,pow_one]

private theorem r4A_N (q : ℂ) (hq : ‖q‖<1) :
    r4A r4N q * RNotes.eulerFunction (q^5) = RNotes.ramanujanTheta (-(q^2)) (-(q^3)) := by
  rw [← r4A_five, ← r4A_union r4N r4Five q hq (by intro k hk; simp [r4N,r4Five]; omega)]
  have h : r4A (fun k => r4N k ∨ r4Five k) q = r4A (r4Triple 2 3 5) q := by
    apply r4A_congr
    intro k hk
    unfold r4Triple r4N r4Five
    rw [r4AP_mod 2 5 k (by decide) (by decide) hk,
      r4AP_mod 3 5 k (by decide) (by decide) hk,
      r4AP_mod 5 5 k (by decide) (by decide) hk]
    norm_num <;> tauto
  rw [h,r4A_triple 2 3 5 (by decide) (by decide) (by decide) (by decide) q hq]

private theorem r4Quintuple :
    (r4T 7 8 0 + r4T 2 13 1)*r4P ℂ r4D =
      r4P ℂ r4N * r4P ℂ r4Five := by
  apply r4Eval_unique _ _ (fun q => r4A r4N q * RNotes.eulerFunction (q^5))
  · intro q hq
    have hq' : ‖q‖<1 := by linarith
    have h := r4Eval_mul (r4Eval_add (r4T_eval 7 8 0 (by decide) (by decide) q hq')
      (r4T_eval 2 13 1 (by decide) (by decide) q hq')) (r4P_eval r4D q hq)
    have he := RNotes.PartI.Chapter01.Entry_1_3_1_Products.NP_core q hq'
    simp only [RNotes.PartI.Chapter01.Entry_1_2_2.NP,one_pow,one_mul] at he
    rw [← r4A_D q hq', ← r4A_N q hq'] at he
    have hq5 := RNotes.PartI.Chapter01.Entry_1_3_1_Products.norm_power_lt_one q hq' 5 (by decide)
    have hne : RNotes.eulerFunction (q^5) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq5 hq5
    have hh : (RNotes.ramanujanTheta (-(q^7)) (-(q^8)) +
        q*RNotes.ramanujanTheta (-(q^2)) (-(q^13))) * r4A r4D q =
        r4A r4N q * RNotes.eulerFunction (q^5) := by
      apply mul_right_cancel₀ hne
      linear_combination he
    simpa only [pow_zero,pow_one,one_mul,hh] using h
  · intro q hq
    simpa only [r4A_five] using r4Eval_mul (r4P_eval r4N q hq) (r4P_eval r4Five q hq)

private theorem r4C_times_five :
    r4C ℂ * r4P ℂ r4Five = r4T 7 8 0 + r4T 2 13 1 := by
  have h := congrArg (fun p : PowerSeries ℂ => p * r4G ℂ r4D) r4Quintuple
  change (_ * r4P ℂ r4D)*r4G ℂ r4D = (_ * _)*r4G ℂ r4D at h
  rw [mul_assoc,r4PG,mul_one] at h
  rw [h,r4C]
  ring

theorem r4C_section :
    r4Section (r4C ℂ) = r4G ℂ (fun k => ¬ r4Triple 37 38 75 k) +
      X^4 * r4G ℂ (fun k => ¬ r4Triple 62 13 75 k) := by
  have h := congrArg r4Section r4C_times_five
  change r4Section (r4C ℂ * r4P ℂ r4Five) = r4Section (_+_) at h
  rw [r4P_five_expand,r4Section_mul_expand,r4Section_add,r4Section_T1,r4Section_T2,
    r4T_shift 62 13 4,r4T_triple 37 38 75 (by decide) (by decide) (by decide) (by decide),
    r4T_triple 62 13 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4G ℂ (fun _ => True)) h
  change (_ * _)*r4G ℂ (fun _ => True) = (_+_)*r4G ℂ (fun _ => True) at hh
  rw [mul_assoc,r4PG,mul_one,add_mul,mul_assoc,r4P_G_complement,r4P_G_complement] at hh
  exact hh

/-! ## Five-sections at all residues -/

def r4SectionR (R : ℕ) (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => p.coeff (5*n+R))

private theorem r4SectionR_add (R : ℕ) (p q : PowerSeries ℂ) :
    r4SectionR R (p+q) = r4SectionR R p + r4SectionR R q := by
  ext d
  simp [r4SectionR]

private theorem r4SectionR_mul_expand (R : ℕ) (hR : R < 5) (p q : PowerSeries ℂ) :
    r4SectionR R (p * PowerSeries.expand 5 (by decide) q) = r4SectionR R p * q := by
  ext d
  have h := RNotesQseries.PartIV.Ch19.coeff_mul_expand_of_lt ℂ 5
    (by decide) p q d R hR
  rw [r4SectionR, PowerSeries.coeff_mk, h, mul_comm (r4SectionR R p) q,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [r4SectionR, PowerSeries.coeff_mk, mul_comm]

private theorem r4SectionR_theta (R : ℕ) (a b c A B C : ℕ) (r : ℤ) (s : ℂ)
    (he : ∀ k : ℤ, r4E a b c (5*k+r) = 5*r4E A B C k + R)
    (hr : ∀ k : ℤ, ∀ n : ℕ, r4E a b c k = 5*n+R → ∃ l : ℤ, k=5*l+r)
    (hs : ∀ k : ℤ, (-1:ℂ)^(5*k+r) = s*(-1:ℂ)^k) :
    r4SectionR R (r4T a b c) = PowerSeries.C s * r4T A B C := by
  classical
  ext n
  rw [PowerSeries.coeff_C_mul]
  simp only [r4SectionR, r4T, PowerSeries.coeff_mk]
  let f : ℤ → ℂ := fun k => if r4E a b c k=5*n+R then (-1:ℂ)^k else 0
  let e : ℤ → ℤ := fun k => 5*k+r
  have hinj : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hsup : Function.support f ⊆ Set.range e := by
    intro k hk
    have h : r4E a b c k=5*n+R := by
      by_contra hn
      exact hk (by simp [f,hn])
    obtain ⟨l,hl⟩ := hr k n h
    exact ⟨l,hl.symm⟩
  change (∑' k, f k) = _
  rw [← hinj.tsum_eq hsup, ← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [f,e]
  rw [he,hs]
  by_cases h : r4E A B C k=n
  · simp [h]
  · have hh : 5*r4E A B C k+R ≠ 5*n+R := by omega
    simp [h,hh]

private theorem r4SectionR_T1_2 :
    r4SectionR 2 (r4T 7 8 0) = -r4T 52 23 1 := by
  have h : r4SectionR 2 (r4T 7 8 0) = PowerSeries.C (-1:ℂ) * r4T 52 23 1 := by
    apply r4SectionR_theta 2 7 8 0 52 23 1 1 (-1)
    · intro k
      have h1 := r4E2 7 8 0 (5*k+1)
      have h2 := r4E2 52 23 1 k
      norm_num at h1 h2
      have hh : (r4E 7 8 0 (5*k+1):ℤ)=5*(r4E 52 23 1 k:ℤ)+2 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 7 8 0 k
      have h2 : (r4E 7 8 0 k:ℤ)=5*(n:ℤ)+2 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - k = 10*(n:ℤ) + 4 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - k = 10*(n:ℤ) + 4 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 1 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
      <;> ring
  simpa using h

private theorem r4SectionR_T2_2 :
    r4SectionR 2 (r4T 2 13 1) = r4T 2 73 8 := by
  have h : r4SectionR 2 (r4T 2 13 1) = PowerSeries.C (1:ℂ) * r4T 2 73 8 := by
    apply r4SectionR_theta 2 2 13 1 2 73 8 (-2) 1
    · intro k
      have h1 := r4E2 2 13 1 (5*k+(-2))
      have h2 := r4E2 2 73 8 k
      norm_num at h1 h2
      have hh : (r4E 2 13 1 (5*k+(-2)):ℤ)=5*(r4E 2 73 8 k:ℤ)+2 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 2 13 1 k
      have h2 : (r4E 2 13 1 k:ℤ)=5*(n:ℤ)+2 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 11*k + 2 = 10*(n:ℤ) + 4 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 11*k + 2 = 10*(n:ℤ) + 4 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 3 := by omega
      refine ⟨k/5 + 1, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
  simpa using h

theorem r4C_section2 :
    r4SectionR 2 (r4C ℂ) = -X * r4G ℂ (fun k => ¬ r4Triple 52 23 75 k) +
      X^8 * r4G ℂ (fun k => ¬ r4Triple 2 73 75 k) := by
  have h := congrArg (r4SectionR 2) r4C_times_five
  change r4SectionR 2 (r4C ℂ * r4P ℂ r4Five) = r4SectionR 2 (_+_) at h
  rw [r4P_five_expand,r4SectionR_mul_expand 2 (by norm_num),r4SectionR_add,
    r4SectionR_T1_2,r4SectionR_T2_2,
    r4T_shift 52 23 1,r4T_triple 52 23 75 (by decide) (by decide) (by decide) (by decide),
    r4T_shift 2 73 8,r4T_triple 2 73 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4G ℂ (fun _ => True)) h
  change (_ * _)*r4G ℂ (fun _ => True) = (_+_)*r4G ℂ (fun _ => True) at hh
  rw [mul_assoc,r4PG,mul_one,add_mul] at hh
  rw [show (-(X^1 * r4P ℂ (r4Triple 52 23 75))) * r4G ℂ (fun _ => True) =
      -(X^1 * (r4P ℂ (r4Triple 52 23 75) * r4G ℂ (fun _ => True))) by ring,
    show (X^8 * r4P ℂ (r4Triple 2 73 75)) * r4G ℂ (fun _ => True) =
      X^8 * (r4P ℂ (r4Triple 2 73 75) * r4G ℂ (fun _ => True)) by ring] at hh
  rw [r4P_G_complement, r4P_G_complement] at hh
  simpa using hh

private theorem r4SectionR_T1_3 :
    r4SectionR 3 (r4T 7 8 0) = -r4T 22 53 1 := by
  have h : r4SectionR 3 (r4T 7 8 0) = PowerSeries.C (-1:ℂ) * r4T 22 53 1 := by
    apply r4SectionR_theta 3 7 8 0 22 53 1 (-1) (-1)
    · intro k
      have h1 := r4E2 7 8 0 (5*k+(-1))
      have h2 := r4E2 22 53 1 k
      norm_num at h1 h2
      have hh : (r4E 7 8 0 (5*k+(-1)):ℤ)=5*(r4E 22 53 1 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 7 8 0 k
      have h2 : (r4E 7 8 0 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - k = 10*(n:ℤ) + 6 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - k = 10*(n:ℤ) + 6 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 4 := by omega
      refine ⟨(k+1)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
      <;> ring
  simpa using h

private theorem r4SectionR_T2_3 :
    r4SectionR 3 (r4T 2 13 1) = -r4T 47 28 0 := by
  have h : r4SectionR 3 (r4T 2 13 1) = PowerSeries.C (-1:ℂ) * r4T 47 28 0 := by
    apply r4SectionR_theta 3 2 13 1 47 28 0 1 (-1)
    · intro k
      have h1 := r4E2 2 13 1 (5*k+1)
      have h2 := r4E2 47 28 0 k
      norm_num at h1 h2
      have hh : (r4E 2 13 1 (5*k+1):ℤ)=5*(r4E 47 28 0 k:ℤ)+3 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 2 13 1 k
      have h2 : (r4E 2 13 1 k:ℤ)=5*(n:ℤ)+3 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 11*k + 2 = 10*(n:ℤ) + 6 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 11*k + 2 = 10*(n:ℤ) + 6 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 1 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
      <;> ring
  simpa using h

theorem r4C_section3 :
    r4SectionR 3 (r4C ℂ) = -X * r4G ℂ (fun k => ¬ r4Triple 22 53 75 k) -
      r4G ℂ (fun k => ¬ r4Triple 47 28 75 k) := by
  have h := congrArg (r4SectionR 3) r4C_times_five
  change r4SectionR 3 (r4C ℂ * r4P ℂ r4Five) = r4SectionR 3 (_+_) at h
  rw [r4P_five_expand,r4SectionR_mul_expand 3 (by norm_num),r4SectionR_add,
    r4SectionR_T1_3,r4SectionR_T2_3,
    r4T_shift 22 53 1,r4T_triple 22 53 75 (by decide) (by decide) (by decide) (by decide),
    r4T_triple 47 28 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4G ℂ (fun _ => True)) h
  change (_ * _)*r4G ℂ (fun _ => True) = (_-_)*r4G ℂ (fun _ => True) at hh
  rw [mul_assoc,r4PG,mul_one,sub_mul] at hh
  rw [show (-(X^1 * r4P ℂ (r4Triple 22 53 75))) * r4G ℂ (fun _ => True) =
      -(X^1 * (r4P ℂ (r4Triple 22 53 75) * r4G ℂ (fun _ => True))) by ring,
    show (r4P ℂ (r4Triple 47 28 75)) * r4G ℂ (fun _ => True) =
      (r4P ℂ (r4Triple 47 28 75) * r4G ℂ (fun _ => True)) by ring] at hh
  rw [r4P_G_complement, r4P_G_complement] at hh
  simpa using hh

private theorem r4SectionR_T1_4 :
    r4SectionR 4 (r4T 7 8 0) = r4T 67 8 5 := by
  have h : r4SectionR 4 (r4T 7 8 0) = PowerSeries.C (1:ℂ) * r4T 67 8 5 := by
    apply r4SectionR_theta 4 7 8 0 67 8 5 2 1
    · intro k
      have h1 := r4E2 7 8 0 (5*k+2)
      have h2 := r4E2 67 8 5 k
      norm_num at h1 h2
      have hh : (r4E 7 8 0 (5*k+2):ℤ)=5*(r4E 67 8 5 k:ℤ)+4 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 7 8 0 k
      have h2 : (r4E 7 8 0 k:ℤ)=5*(n:ℤ)+4 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - k = 10*(n:ℤ) + 8 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - k = 10*(n:ℤ) + 8 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 2 := by omega
      refine ⟨k/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
      <;> ring
  simpa using h

private theorem r4SectionR_T2_4 :
    r4SectionR 4 (r4T 2 13 1) = -r4T 17 58 2 := by
  have h : r4SectionR 4 (r4T 2 13 1) = PowerSeries.C (-1:ℂ) * r4T 17 58 2 := by
    apply r4SectionR_theta 4 2 13 1 17 58 2 (-1) (-1)
    · intro k
      have h1 := r4E2 2 13 1 (5*k+(-1))
      have h2 := r4E2 17 58 2 k
      norm_num at h1 h2
      have hh : (r4E 2 13 1 (5*k+(-1)):ℤ)=5*(r4E 17 58 2 k:ℤ)+4 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 2 13 1 k
      have h2 : (r4E 2 13 1 k:ℤ)=5*(n:ℤ)+4 := by exact_mod_cast h
      norm_num at h1
      have hlin : 15*k*k - 11*k + 2 = 10*(n:ℤ) + 8 := by nlinarith only [h1, h2]
      set m : ℤ := k*k with hm
      have hlin' : 15*m - 11*k + 2 = 10*(n:ℤ) + 8 := by
        rw [hm]; ring_nf at hlin ⊢; exact hlin
      have hk : k % 5 = 4 := by omega
      refine ⟨(k+1)/5, by omega⟩
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
      <;> ring
  simpa using h

theorem r4C_section4 :
    r4SectionR 4 (r4C ℂ) = X^5 * r4G ℂ (fun k => ¬ r4Triple 67 8 75 k) -
      X^2 * r4G ℂ (fun k => ¬ r4Triple 17 58 75 k) := by
  have h := congrArg (r4SectionR 4) r4C_times_five
  change r4SectionR 4 (r4C ℂ * r4P ℂ r4Five) = r4SectionR 4 (_+_) at h
  rw [r4P_five_expand,r4SectionR_mul_expand 4 (by norm_num),r4SectionR_add,
    r4SectionR_T1_4,r4SectionR_T2_4,
    r4T_shift 67 8 5,r4T_triple 67 8 75 (by decide) (by decide) (by decide) (by decide),
    r4T_shift 17 58 2,r4T_triple 17 58 75 (by decide) (by decide) (by decide) (by decide)] at h
  have hh := congrArg (fun p : PowerSeries ℂ => p * r4G ℂ (fun _ => True)) h
  change (_ * _)*r4G ℂ (fun _ => True) = (_-_)*r4G ℂ (fun _ => True) at hh
  rw [mul_assoc,r4PG,mul_one,sub_mul] at hh
  rw [show (X^5 * r4P ℂ (r4Triple 67 8 75)) * r4G ℂ (fun _ => True) =
      X^5 * (r4P ℂ (r4Triple 67 8 75) * r4G ℂ (fun _ => True)) by ring,
    show (X^2 * r4P ℂ (r4Triple 17 58 75)) * r4G ℂ (fun _ => True) =
      X^2 * (r4P ℂ (r4Triple 17 58 75) * r4G ℂ (fun _ => True)) by ring] at hh
  rw [r4P_G_complement, r4P_G_complement] at hh
  simpa using hh

/- Exact connection to the platform polynomial: no convergence assumptions. -/
private theorem r4Geom_poly_low (N i : ℕ) :
    r4Low N
      ((↑(∑ j ∈ Finset.range (N+1), (Polynomial.X : Polynomial ℤ)^((i+1)*j)) : PowerSeries ℤ))
      (PowerSeries.expand (i+1) (Nat.succ_ne_zero i) (PowerSeries.mk 1)) := by
  intro d hd
  rw [Polynomial.coeff_coe,Polynomial.finsetSum_coeff,PowerSeries.coeff_expand,PowerSeries.coeff_mk]
  simp only [Pi.one_apply,Polynomial.coeff_X_pow]
  by_cases h : (i+1)∣d
  · obtain ⟨j,hj⟩ := h
    have hjle : j≤N := by
      have hh : j≤(i+1)*j := by
        calc
          j = 1 * j := (Nat.one_mul j).symm
          _ ≤ (i+1)*j := Nat.mul_le_mul_right j (Nat.succ_le_succ (Nat.zero_le i))
      rw [← hj] at hh
      exact hh.trans hd
    have hdiv : (i+1) ∣ d := ⟨j,hj⟩
    rw [if_pos hdiv,Finset.sum_eq_single j]
    · simp [hj]
    · intro k hk hkj
      have hn : (i+1)*k≠d := by
        intro he
        apply hkj
        exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) (he.trans hj)
      simp [hn,Ne.symm hn]
    · intro hnj
      exact False.elim (hnj (Finset.mem_range.mpr (by omega)))
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : (i+1)*j≠d := fun he => h ⟨j,he.symm⟩
    simp [hn,Ne.symm hn]

private def r4PlatformFac (N k : ℕ) : Polynomial ℤ :=
  if k%5=0 then 1 else if k%5=2 ∨ k%5=3 then 1-Polynomial.X^k
    else ∑ j ∈ Finset.range (N+1), Polynomial.X^(k*j)

private theorem r4Platform_low (N i : ℕ) :
    r4Low N (↑(r4PlatformFac N (i+1)) : PowerSeries ℤ)
      (r4Neg ℤ r4N i * r4Geom ℤ r4D i) := by
  classical
  have h : (i+1)%5<5 := Nat.mod_lt _ (by decide)
  interval_cases hres : (i+1)%5 <;>
    first
    | simpa [r4PlatformFac,r4Neg,r4Geom,r4N,r4D,hres] using r4Geom_poly_low N i
    | simp [r4PlatformFac,r4Neg,r4Geom,r4N,r4D,hres,r4Low,Polynomial.coeff_coe,
        Polynomial.coeff_sub,Polynomial.coeff_one,Polynomial.coeff_X_pow,
        PowerSeries.coeff_one,PowerSeries.coeff_X_pow]

theorem r4V_coeff (N : ℕ) : ch04V N = (r4C ℤ).coeff N := by
  classical
  have hset : Finset.Icc 1 N = (Finset.range N).image (fun i : ℕ => i+1) := by
    ext k
    simp only [Finset.mem_Icc,Finset.mem_image,Finset.mem_range]
    constructor
    · intro h; exact ⟨k-1,by omega,by omega⟩
    · rintro ⟨j,hj,rfl⟩; omega
  have hpoly : ch04ProductTrunc false N = ∏ i ∈ Finset.range N, r4PlatformFac N (i+1) := by
    unfold ch04ProductTrunc
    rw [hset,Finset.prod_image (by
      intro a ha b hb h
      change a+1 = b+1 at h
      omega)]
    rfl
  rw [ch04V,hpoly,r4C,r4P,r4G,← r4Prod_mul _ _ (r4Neg_stable ℤ r4N) (r4Geom_stable ℤ r4D)]
  simp only [r4Prod,PowerSeries.coeff_mk]
  have hh := r4Low_prod N (Finset.range N)
    (fun i => (↑(r4PlatformFac N (i+1)) : PowerSeries ℤ))
    (fun i => r4Neg ℤ r4N i*r4Geom ℤ r4D i)
    (fun i _ => r4Platform_low N i) N le_rfl
  have hco : (↑(∏ i ∈ Finset.range N, r4PlatformFac N (i+1)) : PowerSeries ℤ) =
      ∏ i ∈ Finset.range N, (↑(r4PlatformFac N (i+1)) : PowerSeries ℤ) := by
    simpa only [Polynomial.coeToPowerSeries.ringHom_apply] using
      (map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
        (fun i => r4PlatformFac N (i+1)) (Finset.range N))
  rw [← hco, Polynomial.coeff_coe] at hh
  exact hh



def r4Section1 (p : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => p.coeff (5*n+1))

private theorem r4Section1_add (p q : PowerSeries ℂ) :
    r4Section1 (p+q) = r4Section1 p + r4Section1 q := by
  ext d
  simp [r4Section1]

private theorem r4Section1_mul_expand (p q : PowerSeries ℂ) :
    r4Section1 (p * PowerSeries.expand 5 (by decide) q) = r4Section1 p * q := by
  ext d
  have h := RNotesQseries.PartIV.Ch19.coeff_mul_expand_of_lt ℂ 5
    (by decide) p q d 1 (by decide)
  rw [r4Section1, PowerSeries.coeff_mk, h, mul_comm (r4Section1 p) q,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [r4Section1, PowerSeries.coeff_mk, mul_comm]

private theorem r4Section1_theta (a b c A B C : ℕ) (r : ℤ) (s : ℂ)
    (he : ∀ k : ℤ, r4E a b c (5*k+r) = 5*r4E A B C k + 1)
    (hr : ∀ k : ℤ, ∀ n : ℕ, r4E a b c k = 5*n+1 → ∃ l : ℤ, k=5*l+r)
    (hs : ∀ k : ℤ, (-1:ℂ)^(5*k+r) = s*(-1:ℂ)^k) :
    r4Section1 (r4T a b c) = PowerSeries.C s * r4T A B C := by
  classical
  ext n
  rw [PowerSeries.coeff_C_mul]
  simp only [r4Section1, r4T, PowerSeries.coeff_mk]
  let f : ℤ → ℂ := fun k => if r4E a b c k=5*n+1 then (-1:ℂ)^k else 0
  let e : ℤ → ℤ := fun k => 5*k+r
  have hinj : Function.Injective e := by intro i j h; dsimp [e] at h; omega
  have hsup : Function.support f ⊆ Set.range e := by
    intro k hk
    have h : r4E a b c k=5*n+1 := by
      by_contra hn
      exact hk (by simp [f,hn])
    obtain ⟨l,hl⟩ := hr k n h
    exact ⟨l,hl.symm⟩
  change (∑' k, f k) = _
  rw [← hinj.tsum_eq hsup, ← tsum_mul_left]
  apply tsum_congr
  intro k
  dsimp [f,e]
  rw [he,hs]
  by_cases h : r4E A B C k=n
  · simp [h]
  · have hh : 5*r4E A B C k+1 ≠ 5*n+1 := by omega
    simp [h,hh]

private theorem r4Section1_T1 :
    r4Section1 (r4T 7 8 0) = r4T 7 68 6 := by
  have h : r4Section1 (r4T 7 8 0) = PowerSeries.C (1:ℂ) * r4T 7 68 6 := by
    apply r4Section1_theta 7 8 0 7 68 6 (-2) 1
    · intro k
      have h1 := r4E2 7 8 0 (5*k+(-2))
      have h2 := r4E2 7 68 6 k
      norm_num at h1 h2
      have hh : (r4E 7 8 0 (5*k+(-2)):ℤ)=5*(r4E 7 68 6 k:ℤ)+1 := by
        nlinarith only [h1,h2]
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 7 8 0 k
      have h2 : (r4E 7 8 0 k:ℤ)=5*(n:ℤ)+1 := by exact_mod_cast h
      norm_num at h1
      refine ⟨3*(k*k)-2*(n:ℤ), ?_⟩
      linear_combination h1 - 2*h2
    · intro k
      rw [zpow_add₀ (by norm_num : (-1:ℂ)≠0),zpow_mul]
      norm_num
      <;> ring
  simpa using h

private theorem r4Section1_T2 :
    r4Section1 (r4T 2 13 1) = r4T 32 43 0 := by
  have h : r4Section1 (r4T 2 13 1) = PowerSeries.C (1:ℂ) * r4T 32 43 0 := by
    apply r4Section1_theta 2 13 1 32 43 0 0 1
    · intro k
      have h1 := r4E2 2 13 1 (5*k+0)
      have h2 := r4E2 32 43 0 k
      norm_num at h1 h2
      have hh : (r4E 2 13 1 (5*k+0):ℤ)=5*(r4E 32 43 0 k:ℤ)+1 := by
        simp only [add_zero]
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
        linear_combination h1 - 5*h2
      exact_mod_cast hh
    · intro k n h
      have h1 := r4E2 2 13 1 k
      have h2 : (r4E 2 13 1 k:ℤ)=5*(n:ℤ)+1 := by exact_mod_cast h
      norm_num at h1
      refine ⟨3*(k*k)-2*k-2*(n:ℤ), ?_⟩
      linear_combination h1 - 2*h2
    · intro k
      rw [add_zero,zpow_mul]
      norm_num
  simpa using h

private theorem r4C_section1_raw :
    r4Section1 (r4C ℂ) =
      (r4T 7 68 6 + r4T 32 43 0) * r4G ℂ (fun _ => True) := by
  have h := congrArg r4Section1 r4C_times_five
  change r4Section1 (r4C ℂ * r4P ℂ r4Five) = r4Section1 (_+_) at h
  rw [r4P_five_expand,r4Section1_mul_expand,r4Section1_add,
    r4Section1_T1,r4Section1_T2] at h
  have hu : r4P ℂ (fun _ => True) * r4G ℂ (fun _ => True) = 1 :=
    r4PG ℂ (fun _ => True)
  calc
    r4Section1 (r4C ℂ) = r4Section1 (r4C ℂ) * 1 := (mul_one _).symm
    _ = r4Section1 (r4C ℂ) *
        (r4P ℂ (fun _ => True) * r4G ℂ (fun _ => True)) := by rw [hu]
    _ = (r4Section1 (r4C ℂ) * r4P ℂ (fun _ => True)) *
        r4G ℂ (fun _ => True) := by ring
    _ = _ := by rw [h]

theorem r4C_section1' :
    r4Section1 (r4C ℂ) =
      X^6 * r4G ℂ (fun k => ¬ r4Triple 7 68 75 k) +
        r4G ℂ (fun k => ¬ r4Triple 32 43 75 k) := by
  have h := r4C_section1_raw
  rw [r4T_shift 7 68 6,
    r4T_triple 7 68 75 (by decide) (by decide) (by decide) (by decide),
    r4T_triple 32 43 75 (by decide) (by decide) (by decide) (by decide)] at h
  have h1 : r4P ℂ (r4Triple 7 68 75) * r4G ℂ (fun _ => True) =
      r4G ℂ (fun k => ¬ r4Triple 7 68 75 k) := r4P_G_complement ℂ (r4Triple 7 68 75)
  have h2 : r4P ℂ (r4Triple 32 43 75) * r4G ℂ (fun _ => True) =
      r4G ℂ (fun k => ¬ r4Triple 32 43 75 k) := r4P_G_complement ℂ (r4Triple 32 43 75)
  calc
    r4Section1 (r4C ℂ) = (X^6 * r4P ℂ (r4Triple 7 68 75) + r4P ℂ (r4Triple 32 43 75)) *
        r4G ℂ (fun _ => True) := h
    _ = X^6 * (r4P ℂ (r4Triple 7 68 75) * r4G ℂ (fun _ => True)) +
        (r4P ℂ (r4Triple 32 43 75) * r4G ℂ (fun _ => True)) := by ring
    _ = X^6 * r4G ℂ (fun k => ¬ r4Triple 7 68 75 k) +
        r4G ℂ (fun k => ¬ r4Triple 32 43 75 k) := by rw [h1, h2]

end
end RamanujanLostNotebook.PartI


