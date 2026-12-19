-- Prove2me | solution 1 for RobustTrust.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:42:53.918577+00:00
-- url     : https://prove2.me/submissions/1f8b0c90-5c65-402b-8c93-8d4830ba595c

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

open RobustTrust

private def Good {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (a : ℝ) : Prop :=
  a ∈ Icc (0 : ℝ) 1 ∧ ∃ B, IsRowStochastic B ∧ RowsEqual (P * garbling a B)

private theorem fromMatrix {n k : ℕ} {P : Matrix (Fin n) (Fin k) ℝ} {a : ℝ}
    (ha : 0 ≤ a) (ha' : a < 1) (G : Matrix (Fin k) (Fin k) ℝ)
    (hg : IsRowStochastic G) (hd : ∀ i, a ≤ G i i) (he : RowsEqual (P * G)) : Good P a := by
  let B := Matrix.of fun i j => (G i j - a * (1 : Matrix (Fin k) (Fin k) ℝ) i j) / (1 - a)
  have hp : 0 < 1 - a := by linarith
  refine ⟨⟨ha, ha'.le⟩, B, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    apply div_nonneg _ hp.le
    by_cases h : i = j
    · subst j; simpa using sub_nonneg.mpr (hd i)
    · simpa [Matrix.one_apply, h] using hg.1 i j
  · intro i
    simp only [B, Matrix.of_apply, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hg.2]
    simp [Matrix.one_apply, div_self hp.ne']
  · have e : garbling a B = G := by
      ext i j
      simp only [garbling, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
      rw [mul_div_cancel₀ _ hp.ne']
      ring
    rwa [e]

private def mass {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (w : Fin k → ℝ) (i : Fin n) :=
  ∑ j, P i j * w j

private noncomputable def supp {k : ℕ} (w : Fin k → ℝ) := Finset.univ.filter (fun j => 0 < w j)

private theorem splitMass {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (i₀ : Fin n)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) (c : ℝ) (hc : c ≠ 0)
    (hm : ∀ i, mass P w i = c) (hs : P.rank < (supp w).card) :
    ∃ (u v : Fin k → ℝ) (d e f : ℝ), 0 < d ∧ (∀ i, u i + v i = d * w i) ∧
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ (∀ i, mass P u i = e) ∧ (∀ i, mass P v i = f) ∧
      (supp u).card < (supp w).card ∧ (supp v).card < (supp w).card := by
  let s := supp w
  have dep : ¬ LinearIndepOn ℝ P.col (s : Set (Fin k)) := by
    intro h
    have le := Submodule.finrank_mono (Submodule.span_mono (R := ℝ)
      (Set.range_comp_subset_range (Subtype.val : ↥(s : Set (Fin k)) → Fin k) P.col))
    rw [← P.rank_eq_finrank_span_cols] at le
    have card : Fintype.card ↥(s : Set (Fin k)) ≤ P.rank :=
      (linearIndependent_iff_card_eq_finrank_span.mp h).le.trans le
    exact hs.not_ge (by simpa [s] using card)
  obtain ⟨g, hg, j, hj, hgj⟩ := not_linearIndepOn_finset_iff.mp dep
  let z (l : Fin k) := if l ∈ s then g l else 0
  have hz (i : Fin n) : mass P z i = 0 := by
    have eq := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col] at eq
    simpa [mass, z, Finset.sum_ite_mem, mul_comm] using eq
  have mem (l) : l ∈ s ↔ 0 < w l := by simp [s, supp]
  have outside (l) (hl : l ∉ s) : w l = 0 ∧ z l = 0 :=
    ⟨le_antisymm (le_of_not_gt (mt (mem l).mpr hl)) (hw l), if_neg hl⟩
  let r (l : Fin k) := z l / w l
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image r ⟨j, hj⟩
  obtain ⟨q, hq, hmin⟩ := s.exists_min_image r ⟨j, hj⟩
  have hb (l) : r q * w l ≤ z l ∧ z l ≤ r p * w l := by
    by_cases h : l ∈ s
    · exact ⟨(le_div_iff₀ ((mem l).mp h)).mp (hmin l h),
        (div_le_iff₀ ((mem l).mp h)).mp (hmax l h)⟩
    · simp [(outside l h).1, (outside l h).2]
  have hd : r q < r p := by
    by_contra! he
    have eq : r p = r q := le_antisymm he (hmax q hq)
    have hz' (l) : z l = r q * w l := le_antisymm (by rw [← eq]; exact (hb l).2) (hb l).1
    have hzero : r q * c = 0 := by
      rw [← hm i₀, ← hz i₀]
      simp only [mass, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [hz' l]; ring
    have hq0 := (mul_eq_zero.mp hzero).resolve_right hc
    exact hgj (by simpa [z, hj, hq0] using hz' j)
  let u (l) := r p * w l - z l
  let v (l) := z l - r q * w l
  refine ⟨u, v, r p - r q, r p * c, -(r q * c), sub_pos.mpr hd,
    fun i => by dsimp [u, v]; ring, fun i => sub_nonneg.mpr (hb i).2,
    fun i => sub_nonneg.mpr (hb i).1, ?_, ?_, ?_, ?_⟩
  · intro i
    calc mass P u i = r p * mass P w i - mass P z i := by
          simp only [mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by dsimp [u]; ring
         _ = _ := by rw [hm, hz, sub_zero]
  · intro i
    calc mass P v i = mass P z i - r q * mass P w i := by
          simp only [mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ => by dsimp [v]; ring
         _ = _ := by rw [hm, hz, zero_sub]
  · apply Finset.card_lt_card
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · by_contra hn
      simp [supp, u, (outside l hn).1, (outside l hn).2] at hl
    · have hu : u p = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ ((mem p).mp hp).ne')
      simpa [supp, hu] using h hp
  · apply Finset.card_lt_card
    refine ⟨fun l hl => ?_, fun h => ?_⟩
    · by_contra hn
      simp [supp, v, (outside l hn).1, (outside l hn).2] at hl
    · have hv : v q = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ ((mem q).mp hq).ne').symm
      simpa [supp, hv] using h hq

private theorem balancedMatrix {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ)
    (hP : IsRowStochastic P) (hR : 2 ≤ P.rank) (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i)
    (c : ℝ) (hm : ∀ i, mass P w i = c) :
    ∃ G : Matrix (Fin k) (Fin k) ℝ, (∀ i j, 0 ≤ G i j) ∧ (∀ i, w i ≤ G i i) ∧
      (∀ i, ∑ j, G i j = P.rank * w i) ∧ RowsEqual (P * G) := by
  have hn := P.rank_le_height
  have hk := P.rank_le_width
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  have hr : 1 ≤ (P.rank : ℝ) := by exact_mod_cast (show 1 ≤ P.rank by omega)
  by_cases hc : c = 0
  · subst c
    refine ⟨Matrix.diagonal (fun i => (P.rank : ℝ) * w i), ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Matrix.diagonal_apply]
      split
      · exact mul_nonneg (by positivity) (hw _)
      · exact le_rfl
    · intro i; rw [Matrix.diagonal_apply_eq]; exact le_mul_of_one_le_left (hw _) hr
    · intro i; simp [Matrix.diagonal_apply]
    · have hz (i : Fin n) (j : Fin k) : P i j * w j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => mul_nonneg (hP.1 i l) (hw l))).mp
          (hm i) j (Finset.mem_univ _)
      intro i i'
      funext j
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, mul_left_comm, hz, mul_left_comm (P i' j), hz]
  by_cases hs : (supp w).card ≤ P.rank
  · let a (j : Fin k) : ℝ := (if j ∈ supp w then 1 else 0) +
        (if j = j₀ then (P.rank : ℝ) - (supp w).card else 0)
    have hr' : 0 ≤ (P.rank : ℝ) - (supp w).card := sub_nonneg.mpr (by exact_mod_cast hs)
    have ha (j) : 0 ≤ a j := by unfold a; split_ifs <;> linarith
    have hsum : ∑ j, a j = (P.rank : ℝ) := by
      simp [a, Finset.sum_add_distrib, Finset.sum_ite_mem]
    let G := Matrix.of (fun i j => w i * a j)
    refine ⟨G, fun i j => mul_nonneg (hw i) (ha j), ?_, ?_, ?_⟩
    · intro i
      rcases (hw i).eq_or_lt with h|h
      · simp [G, ← h]
      · apply le_mul_of_one_le_right h.le
        have hi : i ∈ supp w := by simp [supp, h]
        unfold a; rw [if_pos hi]; split <;> linarith
    · intro i; simp [G, ← Finset.mul_sum, hsum, mul_comm]
    · have h (i : Fin n) (j : Fin k) : (P * G) i j = c * a j := by
        rw [← hm i]
        simp [mass, Matrix.mul_apply, G, Finset.sum_mul, mul_assoc]
      exact fun i i' => funext fun j => (h i j).trans (h i' j).symm
  obtain ⟨u, v, d, e, f, hd, hw', hu, hv, hmu, hmv, su, sv⟩ :=
    splitMass P i₀ w hw c hc hm (lt_of_not_ge hs)
  obtain ⟨U, Un, Ud, Us, Ue⟩ := balancedMatrix P hP hR u hu e hmu
  obtain ⟨V, Vn, Vd, Vs, Ve⟩ := balancedMatrix P hP hR v hv f hmv
  refine ⟨d⁻¹ • (U + V), ?_, ?_, ?_, ?_⟩
  · intro i j
    exact mul_nonneg (inv_nonneg.mpr hd.le) (add_nonneg (Un i j) (Vn i j))
  · intro i
    change w i ≤ d⁻¹ * (U i i + V i i)
    rw [le_inv_mul_iff₀ hd, ← hw']
    exact add_le_add (Ud i) (Vd i)
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, ← Finset.mul_sum,
      Finset.sum_add_distrib, Us, Vs, ← mul_add, hw']
    rw [mul_left_comm, inv_mul_cancel_left₀ hd.ne']
  · intro i i'
    funext j
    simp only [Matrix.mul_smul, Matrix.mul_add, Matrix.smul_apply, Matrix.add_apply, Ue i i', Ve i i']
termination_by (supp w).card

private theorem upperHalf {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (hR : 2 ≤ P.rank)
    {x : ℝ} (hx : Good P x) : x ≤ 1 / 2 := by
  obtain ⟨ha, B, hb, he⟩ := hx
  have hex : ∃ i i', P i ≠ P i' := by
    by_contra! h
    have hn := P.rank_le_height
    let i : Fin n := ⟨0, by omega⟩
    have hr : Set.range P.row = {P i} := by
      ext r
      constructor
      · rintro ⟨j, rfl⟩; exact h j i
      · rintro (rfl : r = P i); exact ⟨i, rfl⟩
    rw [P.rank_eq_finrank_span_row, hr] at hR
    have hle := finrank_span_le_card (R := ℝ) ({P i} : Set (Fin k → ℝ))
    simp at hle
    omega
  obtain ⟨i, i', hn⟩ := hex
  let d (j : Fin k) := P i j - P i' j
  have hpos : 0 < ∑ j, |d j| := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hn
    exact Finset.sum_pos' (fun l _ => abs_nonneg _) ⟨j, Finset.mem_univ _, abs_pos.mpr (sub_ne_zero.mpr hj)⟩
  have bound (j : Fin k) : x * |d j| ≤ (1 - x) * ∑ l, |d l| * B l j := by
    have eq : x * d j = -((1-x) * ∑ l, d l * B l j) := by
      have er : (P * garbling x B) i j = (P * garbling x B) i' j := congrFun (he i i') j
      rw [garbling, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one] at er
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at er
      simp only [d, sub_mul, Finset.sum_sub_distrib]
      linarith only [er]
    rw [show x * |d j| = |x * d j| by rw [abs_mul, abs_of_nonneg ha.1], eq, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr ha.2)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ha.2)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro l _
    rw [abs_mul, abs_of_nonneg (hb.1 l j)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => bound j)
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h
  simp only [← Finset.mul_sum, hb.2, mul_one] at h
  linarith [le_of_mul_le_mul_right h hpos]

private theorem garbProps {k : ℕ} {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {B : Matrix (Fin k) (Fin k) ℝ} (hb : IsRowStochastic B) :
    IsRowStochastic (garbling a B) ∧ ∀ i, a ≤ garbling a B i i := by
  have h := sub_nonneg.mpr ha.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    simp only [garbling, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    exact add_nonneg (mul_nonneg ha.1 (by split <;> norm_num)) (mul_nonneg h (hb.1 i j))
  · intro i
    simp [garbling, Finset.sum_add_distrib, ← Finset.mul_sum, Matrix.one_apply, hb.2]
  · intro i
    simpa [garbling] using mul_nonneg h (hb.1 i i)

private theorem fullRank {n k : ℕ} (P : Matrix (Fin n) (Fin k) ℝ) (hP : IsRowStochastic P)
    (hR : 2 ≤ P.rank) (hk : P.rank = k) {x : ℝ} (hx : Good P x) : x ≤ 1 / (k : ℝ) := by
  have hn := P.rank_le_height
  let i₀ : Fin n := ⟨0, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  have li : LinearIndependent ℝ P.col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_cols,
      hk, Fintype.card_fin]
  obtain ⟨ha, B, hb, he⟩ := hx
  let G := garbling x B
  obtain ⟨hg, hd⟩ := garbProps ha hb
  have eq (j l : Fin k) : G l j = (P * G) i₀ j := by
    apply sub_eq_zero.mp
    apply Fintype.linearIndependent_iff.mp li (fun l => G l j - (P * G) i₀ j) _ l
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change ∑ l, (G l j - (P * G) i₀ j) * P i l = 0
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.2, mul_one, sub_eq_zero]
    have hr : (P * G) i j = (P * G) i₀ j := congrFun (he i i₀) j
    simpa [Matrix.mul_apply, mul_comm] using hr
  have h (j) : x ≤ G j₀ j := by
    rw [eq, ← eq j j]; exact hd _
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    show ∑ j, G j₀ j = 1 from hg.2 j₀] at hh
  rw [le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < k), mul_comm]
  exact hh

theorem solution {n k : ℕ} (Pm : Matrix (Fin n) (Fin k) ℝ) (hP : IsRowStochastic Pm)
    (hR : 2 ≤ Pm.rank) :
    1 / (Pm.rank : ℝ) ≤ mvaMat Pm ∧ mvaMat Pm ≤ 1 / 2 ∧
      (Pm.rank = k → mvaMat Pm = 1 / (k : ℝ)) := by
  have hr : (2 : ℝ) ≤ Pm.rank := by exact_mod_cast hR
  have hp : (0 : ℝ) < Pm.rank := by linarith
  obtain ⟨G, hg, hd, hs, he⟩ := balancedMatrix Pm hP hR (fun _ => 1) (fun _ => zero_le_one)
    1 (fun i => by simp [mass, hP.2])
  have good : Good Pm (1 / (Pm.rank : ℝ)) := by
    apply fromMatrix (by positivity) ((div_lt_iff₀ hp).mpr (by linarith)) ((Pm.rank : ℝ)⁻¹ • G)
    · constructor
      · intro i j; exact mul_nonneg (inv_nonneg.mpr hp.le) (hg i j)
      · intro i; simp [← Finset.mul_sum, hs, hp.ne']
    · intro i
      rw [one_div, Matrix.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_right (inv_nonneg.mpr hp.le) (hd i)
    · intro i i'; funext j
      simp only [Matrix.mul_smul, Matrix.smul_apply, he i i']
  change 1 / (Pm.rank : ℝ) ≤ sSup {x | Good Pm x} ∧ _
  have low := le_csSup (s := {x | Good Pm x}) ⟨1, fun _ h => h.1.2⟩ good
  refine ⟨low, csSup_le ⟨_, good⟩ (fun _ h => upperHalf Pm hR h), fun h => ?_⟩
  refine le_antisymm (csSup_le ⟨_, good⟩ (fun _ hh => fullRank Pm hP hR h hh)) ?_
  rw [h] at low
  exact low
