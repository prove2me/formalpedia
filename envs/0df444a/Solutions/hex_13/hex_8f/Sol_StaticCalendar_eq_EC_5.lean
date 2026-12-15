-- Prove2me | solution 1 for StaticCalendar.eq_EC_5
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:08:01.478364+00:00
-- url     : https://prove2.me/submissions/3d78b426-5848-439f-b4ce-8913c754c3f6

import Mathlib
import Definitions.hex_dd.hex_f6.Def_StaticCalendar_Assumption2
import Definitions.hex_d2.hex_33.Def_StaticCalendar_IsLPFeasible
import Definitions.hex_ca.hex_56.Def_StaticCalendar_pC

open MeasureTheory
open StaticCalendar

theorem key_ineq {ι : Type*} (s : Finset ι) (w p a q : ι → ℝ) (hw : ∀ α ∈ s, 0 ≤ w α)
    (h : ∀ α ∈ s, ∀ β ∈ s, p β < p α → a β * q α ≤ a α * q β) :
    (∑ α ∈ s, w α * p α * q α) * (∑ α ∈ s, w α * a α) ≤
      (∑ α ∈ s, w α * p α * a α) * (∑ α ∈ s, w α * q α) := by
  have hterm : ∀ α ∈ s, ∀ β ∈ s,
      0 ≤ w α * w β * ((p α - p β) * (a α * q β - q α * a β)) := by
    intro α hα β hβ
    apply mul_nonneg (mul_nonneg (hw α hα) (hw β hβ))
    rcases lt_trichotomy (p β) (p α) with hlt | heq | hgt
    · have := h α hα β hβ hlt
      apply mul_nonneg <;> nlinarith
    · rw [heq]; simp
    · have := h β hβ α hα hgt
      apply mul_nonneg_of_nonpos_of_nonpos <;> nlinarith
  have hsum : 0 ≤ ∑ α ∈ s, ∑ β ∈ s, w α * w β * ((p α - p β) * (a α * q β - q α * a β)) :=
    Finset.sum_nonneg fun α hα => Finset.sum_nonneg fun β hβ => hterm α hα β hβ
  have e1 : (∑ α ∈ s, w α * p α * a α) * (∑ α ∈ s, w α * q α) -
      (∑ α ∈ s, w α * p α * q α) * (∑ α ∈ s, w α * a α) =
      ∑ α ∈ s, ∑ β ∈ s, w α * w β * (p α * (a α * q β - q α * a β)) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  have e2 : ∑ α ∈ s, ∑ β ∈ s, w α * w β * (p α * (a α * q β - q α * a β)) =
      ∑ α ∈ s, ∑ β ∈ s, w α * w β * (- p β * (a α * q β - q α * a β)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    ring
  have e3 : ∑ α ∈ s, ∑ β ∈ s, w α * w β * ((p α - p β) * (a α * q β - q α * a β)) =
      ∑ α ∈ s, ∑ β ∈ s, w α * w β * (p α * (a α * q β - q α * a β)) +
      ∑ α ∈ s, ∑ β ∈ s, w α * w β * (- p β * (a α * q β - q α * a β)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    ring
  linarith

theorem sum_conv {n m : ℕ} (fam : Finset (Assortment n m)) (i : Fin n)
    (x : Assortment n m → ℝ) (g : Assortment n m → Fin m → ℝ) :
    ∑ S ∈ fam, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S), g S j =
      ∑ α ∈ (fam ×ˢ (Finset.univ : Finset (Fin m))).filter (fun α => (i, α.2) ∈ α.1),
        x α.1 * g α.1 α.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem solution {n m T : ℕ} (I : DemandModel n m) (b : Fin n → ℝ) (x : Assortment n m → ℝ)
    (h2 : Assumption2 I) (hx : IsLPFeasible I T b x) (i : Fin n) (c : ℝ)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    pC I x i * ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
        ∫ Q, min c (Q (i, j)) ∂I.D S ≤
      ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
        I.p j * ∫ Q, min c (Q (i, j)) ∂I.D S := by
  set s := (I.family ×ˢ (Finset.univ : Finset (Fin m))).filter (fun α => (i, α.2) ∈ α.1)
  have hmem : ∀ α ∈ s, α.1 ∈ I.family := fun α hα => (Finset.mem_product.1 (Finset.mem_filter.1 hα).1).1
  let w : Assortment n m × Fin m → ℝ := fun α => x α.1
  let pp : Assortment n m × Fin m → ℝ := fun α => I.p α.2
  let a : Assortment n m × Fin m → ℝ := fun α => ∫ Q, min c (Q (i, α.2)) ∂I.D α.1
  let q : Assortment n m × Fin m → ℝ := fun α => I.q α.1 i α.2
  have hw : ∀ α ∈ s, 0 ≤ w α := fun α hα => hx.nonneg _ (hmem α hα)
  have ha : ∀ α ∈ s, 0 ≤ a α := by
    intro α hα
    apply integral_nonneg_of_ae
    filter_upwards [I.demand_mem _ (hmem α hα)] with Q hQ
    exact le_min hc.1 (hQ _).1
  have hq : ∀ α ∈ s, 0 ≤ q α := by
    intro α hα
    apply integral_nonneg_of_ae
    filter_upwards [I.demand_mem _ (hmem α hα)] with Q hQ
    exact (hQ _).1
  have hA : ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
        ∫ Q, min c (Q (i, j)) ∂I.D S = ∑ α ∈ s, w α * a α := sum_conv _ _ _ _
  have hB : ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
        I.p j * ∫ Q, min c (Q (i, j)) ∂I.D S = ∑ α ∈ s, w α * pp α * a α := by
    rw [sum_conv]; exact Finset.sum_congr rfl fun α _ => by simp only [w, pp, a]; ring
  have hN : ∑ S ∈ I.family, x S * ∑ j ∈ Finset.univ.filter (fun j => (i, j) ∈ S),
        I.p j * I.q S i j = ∑ α ∈ s, w α * pp α * q α := by
    rw [sum_conv]; exact Finset.sum_congr rfl fun α _ => by simp only [w, pp, q]; ring
  have hR : rho I x i = ∑ α ∈ s, w α * q α := sum_conv _ _ _ _
  have hkey := key_ineq s w pp a q hw (by
    intro α hα β hβ hlt
    exact h2 i α.1 (hmem α hα) β.1 (hmem β hβ) α.2 β.2 hlt c hc)
  have hBnn : 0 ≤ ∑ α ∈ s, w α * pp α * a α := Finset.sum_nonneg fun α hα =>
    mul_nonneg (mul_nonneg (hw α hα) (I.p_pos _).le) (ha α hα)
  have hRnn : 0 ≤ ∑ α ∈ s, w α * q α := Finset.sum_nonneg fun α hα =>
    mul_nonneg (hw α hα) (hq α hα)
  rw [hA, hB]
  unfold pC
  rw [hN, hR]
  rcases hRnn.lt_or_eq with hpos | hzero
  · rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    exact hkey
  · rw [← hzero, div_zero, zero_mul]
    exact hBnn
