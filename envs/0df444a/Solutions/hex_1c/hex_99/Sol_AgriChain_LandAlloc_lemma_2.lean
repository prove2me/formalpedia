-- Prove2me | solution 1 for AgriChain.LandAlloc.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:33:30.169597+00:00
-- url     : https://prove2.me/submissions/3b29c378-e215-4587-b3ba-cf52eafa32d4

import Mathlib
import Definitions.hex_cb.hex_f9.Def_AgriChain_LandAlloc_Model

open AgriChain.LandAlloc

namespace A_Agri2

theorem prices (pe po c K : ℝ) (hK : 0 < K) (hpo : 0 ≤ po) (hpoc : po ≤ pe - c)
    (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    wtp1 (symChain pe po c K) y1 y2 = wtp2 (symChain pe po c K) y1 y2 ∧
      finalPrices (symChain pe po c K) y1 y2 = (wtp2 (symChain pe po c K) y1 y2, po) := by
  have hm : min K (max (y1 + y2 - K) 0) ≤ min K (y1 + y2) :=
    min_le_min le_rfl (max_le (by linarith) (by linarith))
  have hset : wtpSet1 (symChain pe po c K) y1 y2 = wtpSet2 (symChain pe po c K) y1 y2 := by
    ext p
    simp only [wtpSet1, wtpSet2, Set.mem_setOf_eq, g1, g2, symChain]
    have hc : 0 ≤ pe - c - po := by linarith
    have hmm := mul_le_mul_of_nonneg_left hm hc
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun p1 hp1 => ?_⟩
      have h3' := h3 (p + 1) (by linarith)
      have hn : ¬ (p + 1 ≤ po) := by linarith
      simp only [h1, hn, ↓reduceIte] at h3'
      by_cases hp : p ≤ po
      · have e : p = po := le_antisymm hp h1
        subst e
        simp only [hp1, le_refl, ↓reduceIte]; linarith
      · simp only [hp, hp1, ↓reduceIte]; linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun p2 hp2 => ?_⟩
      have h3' := h3 po le_rfl
      have hn : ¬ (p2 ≤ po) := by linarith
      simp only [h1, hn, le_refl, ↓reduceIte] at h3' ⊢
      by_cases hp : p ≤ po
      · have e : p = po := le_antisymm hp h1
        subst e; linarith
      · simp only [hp, ↓reduceIte] at h3'; linarith
  have hw : wtp1 (symChain pe po c K) y1 y2 = wtp2 (symChain pe po c K) y1 y2 := by
    unfold wtp1 wtp2; rw [hset]
  refine ⟨hw, ?_⟩
  unfold finalPrices
  rw [if_pos hw.symm.le]
  rfl


lemma wtp2_mem (pe po c K : ℝ) (hK : 0 < K) (hpo : 0 ≤ po) (hpoc : po ≤ pe - c)
    (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    po ≤ wtp2 (symChain pe po c K) y1 y2 ∧ wtp2 (symChain pe po c K) y1 y2 ≤ pe - c := by
  have hmem : po ∈ wtpSet2 (symChain pe po c K) y1 y2 := by
    refine ⟨le_refl _, hpoc, fun p1 hp1 => ?_⟩
    unfold g2
    split_ifs with e1 e2 e2 <;> simp_all [symChain]
  have hbdd : BddAbove (wtpSet2 (symChain pe po c K) y1 y2) :=
    ⟨pe - c, fun p hp => by simpa [symChain] using hp.2.1⟩
  refine ⟨le_csSup hbdd hmem, csSup_le ⟨po, hmem⟩ (fun p hp => by simpa [symChain] using hp.2.1)⟩

lemma sales1 (C : Chain) (one : Prop) [Decidable one] (y1 y2 : ℝ) (hK1 : 0 < C.K1)
    (hK2 : 0 < C.K2) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    0 ≤ s11 C one y1 y2 ∧ 0 ≤ s12 C one y1 y2 ∧ s11 C one y1 y2 + s12 C one y1 y2 ≤ y1 := by
  unfold s11 s12
  split_ifs
  · refine ⟨le_min hy1 hK1.le, le_min (le_max_right _ _) (le_max_right _ _), ?_⟩
    have h1 := min_le_left (max (y1 - C.K1) 0) (max (C.K2 - y2) 0)
    rcases le_total y1 C.K1 with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)] at *
      linarith
    · rw [min_eq_right h, max_eq_left (by linarith)] at *
      linarith
  · refine ⟨le_min (le_max_right _ _) hK1.le, le_min hy1 (le_max_right _ _), ?_⟩
    set t := max (C.K2 - y2) 0
    have ht : 0 ≤ t := le_max_right _ _
    have h1 := min_le_left (max (y1 - t) 0) C.K1
    rcases le_total y1 t with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)] at *
      linarith
    · rw [min_eq_right h, max_eq_left (by linarith)] at *
      linarith

lemma sales2 (C : Chain) (one : Prop) [Decidable one] (y1 y2 : ℝ) (hK1 : 0 < C.K1)
    (hK2 : 0 < C.K2) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    0 ≤ s21 C one y1 y2 ∧ 0 ≤ s22 C one y1 y2 ∧ s21 C one y1 y2 + s22 C one y1 y2 ≤ y2 := by
  unfold s21 s22
  split_ifs
  · refine ⟨le_min hy2 (le_max_right _ _), le_min (le_max_right _ _) hK2.le, ?_⟩
    set t := max (C.K1 - y1) 0
    have ht : 0 ≤ t := le_max_right _ _
    have h1 := min_le_left (max (y2 - t) 0) C.K2
    rcases le_total y2 t with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)] at *
      linarith
    · rw [min_eq_right h, max_eq_left (by linarith)] at *
      linarith
  · refine ⟨le_min (le_max_right _ _) (le_max_right _ _), le_min hy2 hK2.le, ?_⟩
    have h1 := min_le_left (max (y2 - C.K2) 0) (max (C.K1 - y1) 0)
    rcases le_total y2 C.K2 with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)] at *
      linarith
    · rw [min_eq_right h, max_eq_left (by linarith)] at *
      linarith

lemma f1_bounds (pe po c K : ℝ) (hK : 0 < K) (hpo : 0 ≤ po) (hpoc : po ≤ pe - c)
    (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    0 ≤ f1 (symChain pe po c K) y1 y2 ∧ f1 (symChain pe po c K) y1 y2 ≤ (pe - c) * y1 := by
  obtain ⟨-, hfp⟩ := prices pe po c K hK hpo hpoc y1 y2 hy1 hy2
  obtain ⟨hw1, hw2⟩ := wtp2_mem pe po c K hK hpo hpoc y1 y2 hy1 hy2
  obtain ⟨a1, a2, a3⟩ := sales1 (symChain pe po c K)
    (wtp2 (symChain pe po c K) y1 y2 ≤ wtp1 (symChain pe po c K) y1 y2) y1 y2 hK hK hy1 hy2
  unfold f1
  rw [hfp]
  simp only []
  constructor
  · have := mul_nonneg (le_trans hpo hw1) a1
    have := mul_nonneg hpo a2
    linarith
  · have e1 := mul_le_mul_of_nonneg_right hw2 a1
    have e2 := mul_le_mul_of_nonneg_right hpoc a2
    have e3 := mul_le_mul_of_nonneg_left a3 (le_trans hpo hpoc)
    nlinarith

lemma f2_bounds (pe po c K : ℝ) (hK : 0 < K) (hpo : 0 ≤ po) (hpoc : po ≤ pe - c)
    (y1 y2 : ℝ) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    0 ≤ f2 (symChain pe po c K) y1 y2 ∧ f2 (symChain pe po c K) y1 y2 ≤ (pe - c) * y2 := by
  obtain ⟨-, hfp⟩ := prices pe po c K hK hpo hpoc y1 y2 hy1 hy2
  obtain ⟨hw1, hw2⟩ := wtp2_mem pe po c K hK hpo hpoc y1 y2 hy1 hy2
  obtain ⟨a1, a2, a3⟩ := sales2 (symChain pe po c K)
    (wtp2 (symChain pe po c K) y1 y2 ≤ wtp1 (symChain pe po c K) y1 y2) y1 y2 hK hK hy1 hy2
  unfold f2
  rw [hfp]
  simp only []
  constructor
  · have := mul_nonneg (le_trans hpo hw1) a1
    have := mul_nonneg hpo a2
    linarith
  · have e1 := mul_le_mul_of_nonneg_right hw2 a1
    have e2 := mul_le_mul_of_nonneg_right hpoc a2
    have e3 := mul_le_mul_of_nonneg_left a3 (le_trans hpo hpoc)
    nlinarith

end A_Agri2

theorem solution (pe po c K U A h H L1 L2 : ℝ) (hh : 0 < h ∧ h < 1) (hH : 0 < H) (hK : 0 < K)
    (hpo : 0 ≤ po ∧ po ≤ pe - c) (hL : 0 ≤ L1 ∧ 0 ≤ L2) (hmargin : pe - c < U / (h * H)) :
    ∀ x1 x2 : ℝ, IsEq (symChain pe po c K) (IID h H) U U A A L1 L2 x1 x2 ↔
      (x1 = 0 ∧ x2 = 0) := by
  obtain ⟨hh0, hh1⟩ := hh
  obtain ⟨hpo0, hpoc⟩ := hpo
  have hhH : 0 < h * H := mul_pos hh0 hH
  have hmar : h * H * (pe - c) < U := by
    rw [lt_div_iff₀ hhH] at hmargin; linarith
  set C := symChain pe po c K
  have B1 := A_Agri2.f1_bounds pe po c K hK hpo0 hpoc
  have B2 := A_Agri2.f2_bounds pe po c K hK hpo0 hpoc
  -- payoff bounds
  have F1le : ∀ x1 x2, 0 ≤ x1 → 0 ≤ x2 → F1 C (IID h H) U A x1 x2 ≤ A + x1 * (h * H * (pe - c) - U) := by
    intro x1 x2 hx1 hx2
    have y1 : 0 ≤ x1 * H := mul_nonneg hx1 hH.le
    have y2 : 0 ≤ x2 * H := mul_nonneg hx2 hH.le
    have a := (B1 _ _ y1 y2).2
    have b := (B1 _ _ y1 le_rfl).2
    have c' := (B1 _ _ le_rfl y2).2
    have d := (B1 _ _ (le_refl (0:ℝ)) (le_refl (0:ℝ))).2
    unfold F1 IID
    simp only []
    have p1 : 0 ≤ h ^ 2 := by positivity
    have p2 : 0 ≤ h * (1 - h) := mul_nonneg hh0.le (by linarith)
    have p3 : 0 ≤ (1 - h) * h := mul_nonneg (by linarith) hh0.le
    have p4 : 0 ≤ (1 - h) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left a p1
    have := mul_le_mul_of_nonneg_left b p2
    have := mul_le_mul_of_nonneg_left c' p3
    have := mul_le_mul_of_nonneg_left d p4
    nlinarith
  have F1zero : ∀ x2, 0 ≤ x2 → F1 C (IID h H) U A 0 x2 = A := by
    intro x2 hx2
    have y2 : 0 ≤ x2 * H := mul_nonneg hx2 hH.le
    have c' := B1 _ _ le_rfl y2
    have d := B1 _ _ (le_refl (0:ℝ)) (le_refl (0:ℝ))
    have e1 : f1 C 0 (x2 * H) = 0 := le_antisymm (by linarith [c'.2]) c'.1
    have e2 : f1 C 0 0 = 0 := le_antisymm (by linarith [d.2]) d.1
    unfold F1 IID; simp only [zero_mul, e1, e2]; ring
  have F2le : ∀ x1 x2, 0 ≤ x1 → 0 ≤ x2 → F2 C (IID h H) U A x1 x2 ≤ A + x2 * (h * H * (pe - c) - U) := by
    intro x1 x2 hx1 hx2
    have y1 : 0 ≤ x1 * H := mul_nonneg hx1 hH.le
    have y2 : 0 ≤ x2 * H := mul_nonneg hx2 hH.le
    have a := (B2 _ _ y1 y2).2
    have b := (B2 _ _ y1 le_rfl).2
    have c' := (B2 _ _ le_rfl y2).2
    have d := (B2 _ _ (le_refl (0:ℝ)) (le_refl (0:ℝ))).2
    unfold F2 IID
    simp only []
    have p1 : 0 ≤ h ^ 2 := by positivity
    have p2 : 0 ≤ h * (1 - h) := mul_nonneg hh0.le (by linarith)
    have p3 : 0 ≤ (1 - h) * h := mul_nonneg (by linarith) hh0.le
    have p4 : 0 ≤ (1 - h) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left a p1
    have := mul_le_mul_of_nonneg_left b p2
    have := mul_le_mul_of_nonneg_left c' p3
    have := mul_le_mul_of_nonneg_left d p4
    nlinarith
  have F2zero : ∀ x1, 0 ≤ x1 → F2 C (IID h H) U A x1 0 = A := by
    intro x1 hx1
    have y1 : 0 ≤ x1 * H := mul_nonneg hx1 hH.le
    have b := B2 _ _ y1 le_rfl
    have d := B2 _ _ (le_refl (0:ℝ)) (le_refl (0:ℝ))
    have e1 : f2 C (x1 * H) 0 = 0 := le_antisymm (by linarith [b.2]) b.1
    have e2 : f2 C 0 0 = 0 := le_antisymm (by linarith [d.2]) d.1
    unfold F2 IID; simp only [zero_mul, e1, e2]; ring
  intro x1 x2
  unfold IsEq CarbonDoubleCount.Planner.IsPureNash
  constructor
  · rintro ⟨hfeas, hdev⟩
    have hx1 := hfeas 0
    have hx2 := hfeas 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc] at hx1 hx2
    have d1 := hdev 0 0 (by simp [hL.1])
    have d2 := hdev 1 0 (by simp [hL.2])
    simp only [payoff, Matrix.cons_val_zero, Matrix.cons_val_one, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide),
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)] at d1 d2
    rw [F1zero x2 hx2.1] at d1
    rw [F2zero x1 hx1.1] at d2
    have u1 := F1le x1 x2 hx1.1 hx2.1
    have u2 := F2le x1 x2 hx1.1 hx2.1
    constructor
    · by_contra hne
      have hpos : 0 < x1 := lt_of_le_of_ne hx1.1 (Ne.symm hne)
      nlinarith
    · by_contra hne
      have hpos : 0 < x2 := lt_of_le_of_ne hx2.1 (Ne.symm hne)
      nlinarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun i => ?_, fun i x hx => ?_⟩
    · fin_cases i <;> simp [hL.1, hL.2]
    · fin_cases i
      · simp only [Fin.zero_eta, Set.mem_Icc, Matrix.cons_val_zero] at hx
        simp only [payoff, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
          Function.update_self, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        rw [F1zero 0 le_rfl]
        have := F1le x 0 hx.1 le_rfl
        nlinarith
      · simp only [Fin.mk_one, Set.mem_Icc, Matrix.cons_val_one] at hx
        simp only [payoff, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
        rw [F2zero 0 le_rfl]
        have := F2le 0 x le_rfl hx.1
        nlinarith
