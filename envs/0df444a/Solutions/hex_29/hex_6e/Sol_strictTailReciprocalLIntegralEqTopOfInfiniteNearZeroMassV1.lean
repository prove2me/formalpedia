-- Prove2me | solution 1 for strictTailReciprocalLIntegralEqTopOfInfiniteNearZeroMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:56:08.141872+00:00
-- url     : https://prove2.me/submissions/8a568eb7-3ea2-4031-8158-1ad185140a95

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false

theorem solution
    (rho : Measure ℝ) (b : ℝ) (hb : 0 < b)
    (hInfinite : rho (Ioc 0 b) = ⊤)
    (hFinite : ∀ t : ℝ, 0 < t → rho (Ioc t b) ≠ ⊤) (r : ℝ) (hr : 0 < r) :
    (∫⁻ t in Ioc 0 r, (rho (Ioc t b))⁻¹ ∂rho) = ⊤ := by
  let a (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) * b
  have haPos (n : ℕ) : 0 < a n := by
    dsimp [a]
    positivity
  have haAnti : Antitone a := by
    intro n m hnm
    have hc : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left zero_le_one (by positivity) (add_le_add hc le_rfl))
      hb.le
  have haZero : a 0 = b := by simp [a]
  have haLe (n : ℕ) : a n ≤ b := (haAnti (Nat.zero_le n)).trans_eq haZero
  have haSmall (x : ℝ) (hx : 0 < x) : ∃ n, a n < x := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hx hb)
    exact ⟨n, (mul_lt_mul_of_pos_right hn hb).trans_eq (div_mul_cancel₀ x hb.ne')⟩
  let G (t : ℝ) : ℝ≥0∞ := rho (Ioc t b)
  have hG : Antitone G := fun x y hxy =>
    measure_mono (fun _ ht => ⟨hxy.trans_lt ht.1, ht.2⟩)
  let W : Measure ℝ := rho.withDensity (fun t => (G t)⁻¹)
  have hW (s : Set ℝ) (hs : MeasurableSet s) :
      W s = ∫⁻ t in s, (G t)⁻¹ ∂rho := withDensity_apply _ hs
  let c : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹
  have hTwo : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hTwo
  have hLower (u : ℝ) (hu : 0 < u) (hub : u ≤ b) : c ≤ W (Ioc 0 u) := by
    have hInf : rho (Ioc 0 u) = ⊤ := by
      rw [← Ioc_union_Ioc_eq_Ioc hu.le hub, measure_union_eq_top_iff] at hInfinite
      exact hInfinite.resolve_right (hFinite u hu)
    have hUnion : (⋃ n, Ioc (a n) u) = Ioc 0 u := by
      ext x
      simp only [mem_iUnion, mem_Ioc]
      constructor
      · rintro ⟨n, hnx, hxu⟩
        exact ⟨(haPos n).trans hnx, hxu⟩
      · rintro ⟨hx, hxu⟩
        obtain ⟨n, hn⟩ := haSmall x hx
        exact ⟨n, hn, hxu⟩
    have hMono : Monotone (fun n => Ioc (a n) u) := fun _ _ hnm =>
      fun _ hx => ⟨(haAnti hnm).trans_lt hx.1, hx.2⟩
    have hSup : (⨆ n, rho (Ioc (a n) u)) = ⊤ := by
      rw [← hMono.measure_iUnion, hUnion, hInf]
    have hChoice : ∃ n, G u + 1 < rho (Ioc (a n) u) := by
      by_contra! h
      have hBound := iSup_le h
      rw [hSup] at hBound
      exact (not_le_of_gt (ENNReal.add_lt_top.mpr ⟨(hFinite u hu).lt_top, by simp⟩)) hBound
    obtain ⟨n, hn⟩ := hChoice
    let t := a n
    let m := rho (Ioc t u)
    have hGu : G u ≤ m := (le_self_add.trans hn.le)
    have hmPos : 0 < m := zero_lt_one.trans_le ((le_add_self : (1 : ℝ≥0∞) ≤ G u + 1).trans hn.le)
    have htu : t ≤ u := by
      by_contra! hut
      have he : Ioc t u = ∅ := Ioc_eq_empty (not_lt_of_ge hut.le)
      exact hmPos.ne' (by simp [m, he])
    have hmFin : m ≠ ⊤ :=
      ne_top_of_le_ne_top (hFinite t (haPos n))
        (measure_mono (fun _ hx => ⟨hx.1, hx.2.trans hub⟩))
    have hSplit : G t = m + G u := by
      change rho (Ioc t b) = rho (Ioc t u) + rho (Ioc u b)
      rw [← Ioc_union_Ioc_eq_Ioc htu hub,
        measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    have hGt : G t ≤ m * 2 := by
      rw [hSplit, mul_two]
      exact add_le_add le_rfl hGu
    have hcBound : c ≤ (G t)⁻¹ * m := calc
      c = (m * 2)⁻¹ * m := by
        rw [ENNReal.mul_inv (Or.inr hTwo) (Or.inl hmFin), mul_right_comm,
          ENNReal.inv_mul_cancel hmPos.ne' hmFin, one_mul]
      _ ≤ (G t)⁻¹ * m := mul_le_mul' (ENNReal.inv_le_inv.mpr hGt) le_rfl
    calc
      c ≤ (G t)⁻¹ * m := hcBound
      _ = ∫⁻ _ in Ioc t u, (G t)⁻¹ ∂rho := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Ioc t u, (G x)⁻¹ ∂rho :=
        setLIntegral_mono' measurableSet_Ioc (fun _ hx =>
          ENNReal.inv_le_inv.mpr (hG hx.1.le))
      _ = W (Ioc t u) := (hW _ measurableSet_Ioc).symm
      _ ≤ W (Ioc 0 u) := measure_mono (fun _ hx => ⟨(haPos n).trans hx.1, hx.2⟩)
  by_contra h
  have hf : W (Ioc 0 r) ≠ ⊤ := by
    rw [hW _ measurableSet_Ioc]
    exact h
  let S (n : ℕ) := Ioc 0 (a n)
  have hs : Antitone S := fun _ _ hnm =>
    fun _ hx => ⟨hx.1, hx.2.trans (haAnti hnm)⟩
  have hEmpty : (⋂ n, S n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hmem (n : ℕ) : x ∈ S n := mem_iInter.mp hx n
    obtain ⟨n, hn⟩ := haSmall x (hmem 0).1
    exact (not_lt_of_ge (hmem n).2) hn
  obtain ⟨N, hN⟩ := haSmall r hr
  have hInter := hs.measure_iInter
    (fun n => (measurableSet_Ioc : MeasurableSet (S n)).nullMeasurableSet)
    (μ := W) ⟨N, ne_top_of_le_ne_top hf
      (measure_mono (fun _ hx => ⟨hx.1, hx.2.trans hN.le⟩))⟩
  rw [hEmpty, measure_empty] at hInter
  apply hc0
  exact le_antisymm (hInter ▸ (le_iInf fun n => hLower (a n) (haPos n) (haLe n))) bot_le
