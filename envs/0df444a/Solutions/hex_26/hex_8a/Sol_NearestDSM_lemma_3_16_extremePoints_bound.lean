-- Prove2me | solution 1 for NearestDSM.lemma_3_16_extremePoints_bound
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-15T22:47:31.637528+00:00
-- url     : https://prove2.me/submissions/5de558e3-9d29-465c-83d6-a36a5b656621

import Mathlib
import Definitions.hex_87.hex_69.Def_NearestDSM_Fres
import Definitions.hex_e0.hex_b9.Def_NearestDSM_equivClass
import Definitions.hex_cd.hex_36.Def_NearestDSM_IsMaximalM
import Definitions.hex_e3.hex_47.Def_NearestDSM_Mmax
import Definitions.hex_35.hex_66.Def_NearestDSM_shiftVec
import Theorems.hex_83.hex_89.Thm_NearestDSM_theorem_3_10
import Theorems.hex_72.hex_e0.Thm_NearestDSM_lemma_3_14
open Classical NearestDSM Matrix
private lemma isMaximalM_Mmax {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y : Dual n) : IsMaximalM Xh y (Mmax Xh y) :=
  ⟨fun _ _ => ⟨fun h => if_pos h.le, fun h => by rw [Mmax, if_pos h.ge]; exact ⟨zero_le_one, le_rfl⟩, fun h => if_neg h.not_ge⟩, fun _ _ h => if_pos h⟩
private lemma amatT_mulVec {n : ℕ} (w : Dual n) (a b : Fin (n + 1)) :
    ((Amat n)ᵀ *ᵥ WithLp.ofLp w) (a, b) = WithLp.ofLp w (.inl b) + if h : a.1 < n then WithLp.ofLp w (.inr ⟨a.1, h⟩) else 0 := by
  rw [mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : (∑ j : Fin (n + 1), (Amat n)ᵀ (a, b) (.inl j) * WithLp.ofLp w (.inl j)) = WithLp.ofLp w (.inl b) :=
    (Finset.sum_eq_single b (fun j _ hj => by simp [Amat, hj.symm]) (fun h => absurd (Finset.mem_univ _) h)).trans (by simp [Amat])
  have h2 : (∑ r : Fin n, (Amat n)ᵀ (a, b) (.inr r) * WithLp.ofLp w (.inr r)) = if h : a.1 < n then WithLp.ofLp w (.inr ⟨a.1, h⟩) else 0 := by
    split_ifs with ha
    · refine (Finset.sum_eq_single ⟨a.1, ha⟩ (fun r _ hr => by simp [Amat, Fin.ext_iff, Ne.symm (Fin.val_ne_of_ne hr)]) (fun h => absurd (Finset.mem_univ _) h)).trans (by simp [Amat, Fin.ext_iff])
    · exact Finset.sum_eq_zero fun r _ => by simp [Amat, show a ≠ Fin.castSucc r from fun he => ha (he ▸ r.2)]
  rw [h1, h2]
private lemma ymat_sub_abs_le {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (y z : Dual n) (a b : Fin (n + 1)) :
    |Ymat Xh y a b - Ymat Xh z a b| ≤ 2 * ‖y - z‖ := by
  have h : Ymat Xh y a b - Ymat Xh z a b = ((Amat n)ᵀ *ᵥ WithLp.ofLp (y - z)) (a, b) := by
    simp only [Ymat, add_sub_add_left_eq_sub]; change ((Amat n)ᵀ *ᵥ WithLp.ofLp y - (Amat n)ᵀ *ᵥ WithLp.ofLp z) (a, b) = _; rw [← mulVec_sub]; rfl
  rw [h, amatT_mulVec]
  have h1 : |WithLp.ofLp (y - z) (.inl b)| ≤ ‖y - z‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - z) (.inl b)
  have h2 : |if h : a.1 < n then WithLp.ofLp (y - z) (.inr ⟨a.1, h⟩) else 0| ≤ ‖y - z‖ := by
    split_ifs with ha; exacts [Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - z) (.inr ⟨a.1, ha⟩), by simp]
  exact (abs_add_le _ _).trans (add_le_add h1 h2 |>.trans_eq (two_mul _).symm)
private lemma ymat_shift {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Dual n) (R C : Set (Fin (n + 1))) (hR : Fin.last n ∉ R) (t : ℝ) (a b : Fin (n + 1)) :
    Ymat Xh (z + t • shiftVec R C) a b = Ymat Xh z a b + t * ((if a ∈ R then (1 : ℝ) else 0) + (if b ∈ C then (-1 : ℝ) else 0)) := by
  have hA : ((Amat n)ᵀ *ᵥ WithLp.ofLp (shiftVec R C)) (a, b) = (if a ∈ R then (1 : ℝ) else 0) + (if b ∈ C then (-1 : ℝ) else 0) := by
    rw [amatT_mulVec]; simp only [shiftVec, WithLp.ofLp_toLp, Sum.elim_inl, Sum.elim_inr]
    by_cases ha : a.1 < n
    · rw [dif_pos ha]; have : Fin.castSucc ⟨a.1, ha⟩ = a := Fin.ext rfl; rw [this, add_comm]
    · rw [dif_neg ha]; have : a = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega); rw [this, if_neg hR, add_zero, zero_add]
  simp only [Ymat, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA]; ring
private lemma norm_shiftVec_le {n : ℕ} (R C : Set (Fin (n + 1))) : ‖shiftVec R C‖ ≤ 2 * ((n + 1 : ℕ) : ℝ) := by
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ)), PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
  have hle : ∀ i : Fin (n + 1) ⊕ Fin n, ‖shiftVec R C i‖ ^ 2 ≤ 1 := by rintro (j | r) <;> simp [shiftVec] <;> split_ifs <;> norm_num
  calc ∑ i : Fin (n + 1) ⊕ Fin n, ‖shiftVec R C i‖ ^ 2
      ≤ ∑ _i : Fin (n + 1) ⊕ Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => hle i
    _ = ((n + 1 + n : ℕ) : ℝ) := by simp
    _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) ^ 2 := by push_cast; nlinarith
private noncomputable def rSet {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Dual n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun a => ¬ (bipGraph (Mmax Xh z)).Reachable (.inl (Fin.last n)) (.inl a)
private noncomputable def cSet {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (z : Dual n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun b => ¬ (bipGraph (Mmax Xh z)).Reachable (.inl (Fin.last n)) (.inr b)
private lemma walk_cross {V : Type*} {G : SimpleGraph V} {U : Set V} :
    ∀ {a b : V}, G.Walk a b → a ∈ U → b ∉ U → ∃ x ∈ U, ∃ y ∉ U, G.Adj x y
  | _, _, .nil, ha, hb => (hb ha).elim
  | _, _, .cons hadj w, ha, hb => if h : _ ∈ U then walk_cross w h hb else ⟨_, ha, _, h, hadj⟩
private lemma ind_bound {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ys yt : Dual n) (hconn : (bipGraph (Mmax Xh yt)).Connected) :
    ∀ m : ℕ, ∀ z ∈ equivClass Xh ys, (rSet Xh z).card + (cSet Xh z).card ≤ m →
      ∃ zExt ∈ Set.extremePoints ℝ (equivClass Xh ys), ‖yt - zExt‖ ≤ (1 + 4 * ((n + 1 : ℕ) : ℝ)) ^ m * ‖yt - z‖
  | 0, z, hz, hm => by
    have hR0 : rSet Xh z = ∅ := Finset.card_eq_zero.mp (by omega); have hC0 : cSet Xh z = ∅ := Finset.card_eq_zero.mp (by omega)
    have hz_conn : IsConnectedMat (Mmax Xh z) := by
      rw [IsConnectedMat, SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨.inl (Fin.last n), ?_⟩
      rintro (a | b) <;> by_contra hn <;> [exact Finset.notMem_empty a (hR0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩); exact Finset.notMem_empty b (hC0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)]
    exact ⟨z, (theorem_3_10 Xh ys z hz (Mmax Xh z) (isMaximalM_Mmax Xh z)).mpr hz_conn, by simp⟩
  | m + 1, z, hz, hm => by
    by_cases h0 : (rSet Xh z).card + (cSet Xh z).card = 0
    · obtain ⟨zExt, hzExt, hle⟩ := ind_bound Xh ys yt hconn 0 z hz h0.le
      have h1 : (1 : ℝ) ≤ (1 + 4 * ((n + 1 : ℕ) : ℝ)) ^ (m + 1) := one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 4 * ((n + 1 : ℕ) : ℝ) by positivity])
      exact ⟨zExt, hzExt, hle.trans (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg _))⟩
    · let R : Set (Fin (n + 1)) := ↑(rSet Xh z); let C : Set (Fin (n + 1)) := ↑(cSet Xh z)
      have hlast : Fin.last n ∉ R := by simp [R, rSet]
      have hYneg : ∀ a b, (a ∈ R ∧ b ∉ C) ∨ (a ∉ R ∧ b ∈ C) → Ymat Xh z a b < 0 := fun a b h => by
        by_contra hge; push Not at hge
        have hadj : (bipGraph (Mmax Xh z)).Adj (.inl a) (.inr b) := (SimpleGraph.fromRel_adj _ _ _).mpr ⟨Sum.inl_ne_inr, Or.inl ⟨a, b, rfl, rfl, by simp [Mmax, hge]⟩⟩
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [R, C, Finset.mem_coe, rSet, cSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha hb <;>
          [exact ha (hb.trans hadj.symm.reachable); exact hb (ha.trans hadj.reachable)]
      have hblk : ∀ a b, (a ∈ R ∧ b ∉ C) ∨ (a ∉ R ∧ b ∈ C) → Xmat Xh z a b = 0 := fun a b h => by rw [Xmat, max_eq_right (hYneg a b h).le]
      have hsub (t : ℝ) : rSet Xh (z + t • shiftVec R C) ⊆ rSet Xh z ∧ cSet Xh (z + t • shiftVec R C) ⊆ cSet Xh z := by
        have hle : bipGraph (Mmax Xh z) ≤ bipGraph (Mmax Xh (z + t • shiftVec R C)) := by
          have keep : ∀ a b, 0 ≤ Ymat Xh z a b → 0 ≤ Ymat Xh (z + t • shiftVec R C) a b := fun a b hnn => by
            rw [ymat_shift Xh z R C hlast]
            by_cases ha : a ∈ R <;> by_cases hb : b ∈ C <;>
              [simp [ha, hb, hnn]; exact ((hYneg a b (Or.inl ⟨ha, hb⟩)).not_ge hnn).elim; exact ((hYneg a b (Or.inr ⟨ha, hb⟩)).not_ge hnn).elim; simp [ha, hb, hnn]]
          intro u v huv; rcases (SimpleGraph.fromRel_adj _ _ _).mp huv with ⟨hne, ⟨a, b, rfl, rfl, hM⟩ | ⟨a, b, rfl, rfl, hM⟩⟩ <;>
            [exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨a, b, rfl, rfl, by simp [Mmax, keep a b (by by_contra hlt; simp [Mmax, not_le.mp hlt] at hM)]⟩⟩;
             exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inr ⟨a, b, rfl, rfl, by simp [Mmax, keep a b (by by_contra hlt; simp [Mmax, not_le.mp hlt] at hM)]⟩⟩]
        exact ⟨fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr => (Finset.mem_filter.mp ha).2 (hr.mono hle)⟩, fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hr => (Finset.mem_filter.mp hb).2 (hr.mono hle)⟩⟩
      obtain ⟨u₀, hu₀⟩ : ∃ u : Fin (n + 1) ⊕ Fin (n + 1), Sum.elim (· ∈ R) (· ∈ C) u := by
        rcases Nat.add_pos_iff_pos_or_pos.mp (Nat.pos_iff_ne_zero.mpr h0) with hR | hC
        · obtain ⟨a, ha⟩ := Finset.card_pos.mp hR; exact ⟨.inl a, ha⟩
        · obtain ⟨b, hb⟩ := Finset.card_pos.mp hC; exact ⟨.inr b, hb⟩
      obtain ⟨x, hxU, w, hwU, hadj⟩ := walk_cross (U := {u | Sum.elim (· ∈ R) (· ∈ C) u}) (hconn u₀ (.inl (Fin.last n))).some hu₀ hlast
      have goStep : ∀ (t : ℝ), z + t • shiftVec R C ∈ equivClass Xh ys → |t| ≤ 2 * ‖yt - z‖ →
          (rSet Xh (z + t • shiftVec R C)).card + (cSet Xh (z + t • shiftVec R C)).card < (rSet Xh z).card + (cSet Xh z).card →
          ∃ zExt ∈ Set.extremePoints ℝ (equivClass Xh ys), ‖yt - zExt‖ ≤ (1 + 4 * ((n + 1 : ℕ) : ℝ)) ^ (m + 1) * ‖yt - z‖ := by
        intro t hz' ht hlt; set z' := z + t • shiftVec R C
        have hnz' : ‖yt - z'‖ ≤ (1 + 4 * ((n + 1 : ℕ) : ℝ)) * ‖yt - z‖ := calc
          ‖yt - z'‖ = ‖(yt - z) - t • shiftVec R C‖ := by dsimp only [z']; congr 1; abel
          _ ≤ ‖yt - z‖ + |t| * ‖shiftVec R C‖ := by simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le (yt - z) (t • shiftVec R C)
          _ ≤ ‖yt - z‖ + (2 * ‖yt - z‖) * (2 * ((n + 1 : ℕ) : ℝ)) := add_le_add le_rfl (mul_le_mul ht (norm_shiftVec_le R C) (norm_nonneg _) (by positivity))
          _ = (1 + 4 * ((n + 1 : ℕ) : ℝ)) * ‖yt - z‖ := by ring
        obtain ⟨zExt, hzExt, hle⟩ := ind_bound Xh ys yt hconn m z' hz' (by omega)
        exact ⟨zExt, hzExt, hle.trans ((mul_le_mul_of_nonneg_left hnz' (by positivity)).trans_eq (by rw [pow_succ]; ring))⟩
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hadj with ⟨_, ⟨a₀, b₀, rfl, rfl, hM⟩ | ⟨a₀, b₀, rfl, rfl, hM⟩⟩
      · have hyt_nn : 0 ≤ Ymat Xh yt a₀ b₀ := by by_contra hlt; simp [Mmax, not_le.mp hlt] at hM
        obtain ⟨⟨a₁, b₁⟩, h1_mem, h1_max⟩ := Finset.exists_max_image (rSet Xh z ×ˢ (cSet Xh z)ᶜ) (fun p => Ymat Xh z p.1 p.2) ⟨(a₀, b₀), Finset.mem_product.mpr ⟨hxU, Finset.mem_compl.mpr hwU⟩⟩
        have ha₁ : a₁ ∈ R := (Finset.mem_product.mp h1_mem).1; have hb₁ : b₁ ∉ C := Finset.mem_compl.mp (Finset.mem_product.mp h1_mem).2
        let t : ℝ := -Ymat Xh z a₁ b₁; have ht_pos : 0 < t := neg_pos.mpr (hYneg a₁ b₁ (Or.inl ⟨ha₁, hb₁⟩))
        have heq_z := (lemma_3_14 Xh z R C hlast hblk t).mpr ⟨fun a ha b hb => (hYneg a b (Or.inr ⟨ha, hb⟩)).le.trans ht_pos.le, fun a ha b hb => neg_le_neg (h1_max (a, b) (Finset.mem_product.mpr ⟨ha, Finset.mem_compl.mpr hb⟩))⟩
        have ht_abs : |t| ≤ 2 * ‖yt - z‖ := by have := h1_max (a₀, b₀) (Finset.mem_product.mpr ⟨hxU, Finset.mem_compl.mpr hwU⟩); rw [abs_of_pos ht_pos]; linarith [(abs_le.mp (ymat_sub_abs_le Xh yt z a₀ b₀)).2]
        have ha₁_r : a₁ ∉ rSet Xh (z + t • shiftVec R C) := by
          rw [rSet, Finset.mem_filter, not_and, not_not]; intro _
          have hb₁_r : (bipGraph (Mmax Xh (z + t • shiftVec R C))).Reachable (.inl (Fin.last n)) (.inr b₁) := by by_contra hn; exact hb₁ ((hsub t).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
          have hy0 : Ymat Xh (z + t • shiftVec R C) a₁ b₁ = 0 := by rw [ymat_shift Xh z R C hlast]; simp [ha₁, hb₁, t]
          exact hb₁_r.trans ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨Sum.inr_ne_inl, Or.inr ⟨a₁, b₁, rfl, rfl, by simp [Mmax, hy0]⟩⟩).reachable
        exact goStep t (heq_z.trans hz) ht_abs (Nat.add_lt_add_of_lt_of_le (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(hsub t).1, fun h => ha₁_r (h ▸ ha₁)⟩)) (Finset.card_le_card (hsub t).2))
      · have hyt_nn : 0 ≤ Ymat Xh yt a₀ b₀ := by by_contra hlt; simp [Mmax, not_le.mp hlt] at hM
        obtain ⟨⟨a₁, b₁⟩, h1_mem, h1_max⟩ := Finset.exists_max_image ((rSet Xh z)ᶜ ×ˢ cSet Xh z) (fun p => Ymat Xh z p.1 p.2) ⟨(a₀, b₀), Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hwU, hxU⟩⟩
        have ha₁ : a₁ ∉ R := Finset.mem_compl.mp (Finset.mem_product.mp h1_mem).1; have hb₁ : b₁ ∈ C := (Finset.mem_product.mp h1_mem).2
        let t : ℝ := Ymat Xh z a₁ b₁; have ht_neg : t < 0 := hYneg a₁ b₁ (Or.inr ⟨ha₁, hb₁⟩)
        have heq_z := (lemma_3_14 Xh z R C hlast hblk t).mpr ⟨fun a ha b hb => h1_max (a, b) (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr ha, hb⟩), fun a ha b hb => ht_neg.le.trans (neg_nonneg.mpr (hYneg a b (Or.inl ⟨ha, hb⟩)).le)⟩
        have ht_abs : |t| ≤ 2 * ‖yt - z‖ := by have := h1_max (a₀, b₀) (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hwU, hxU⟩); rw [abs_of_neg ht_neg]; linarith [(abs_le.mp (ymat_sub_abs_le Xh yt z a₀ b₀)).2]
        have hb₁_r : b₁ ∉ cSet Xh (z + t • shiftVec R C) := by
          rw [cSet, Finset.mem_filter, not_and, not_not]; intro _
          have ha₁_r : (bipGraph (Mmax Xh (z + t • shiftVec R C))).Reachable (.inl (Fin.last n)) (.inl a₁) := by by_contra hn; exact ha₁ ((hsub t).1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
          have hy0 : Ymat Xh (z + t • shiftVec R C) a₁ b₁ = 0 := by rw [ymat_shift Xh z R C hlast]; simp [ha₁, hb₁, t]
          exact ha₁_r.trans ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨Sum.inl_ne_inr, Or.inl ⟨a₁, b₁, rfl, rfl, by simp [Mmax, hy0]⟩⟩).reachable
        exact goStep t (heq_z.trans hz) ht_abs (Nat.add_lt_add_of_le_of_lt (Finset.card_le_card (hsub t).1) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(hsub t).2, fun h => hb₁_r (h ▸ hb₁)⟩)))
theorem solution {n : ℕ} (Xh : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (ys : Dual n) :
    ∃ κ₂ > (0 : ℝ), ∀ y yt : Dual n, yt ∈ Set.extremePoints ℝ (equivClass Xh y) → Metric.infDist yt (Set.extremePoints ℝ (equivClass Xh ys)) ≤ κ₂ * Metric.infDist yt (equivClass Xh ys) := by
  refine ⟨(1 + 4 * ((n + 1 : ℕ) : ℝ)) ^ (2 * (n + 1)), by positivity, fun y yt hyt => ?_⟩
  have hconn : (bipGraph (Mmax Xh yt)).Connected := (theorem_3_10 Xh y yt hyt.1 (Mmax Xh yt) (isMaximalM_Mmax Xh yt)).mp hyt
  have hcl : IsClosed (equivClass Xh ys) := by
    have hcont : ∀ a b, Continuous fun z : Dual n => Xmat Xh z a b := fun a b => by
      simp only [Xmat, Ymat, amatT_mulVec]
      refine Continuous.max (continuous_const.add ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ⊕ Fin n => ℝ) (Sum.inl b)).add ?_)) continuous_const
      by_cases h : a.1 < n
      · simp only [dif_pos h]; exact PiLp.continuous_apply 2 (fun _ : Fin (n + 1) ⊕ Fin n => ℝ) (Sum.inr ⟨a.1, h⟩)
      · simp only [dif_neg h]; exact continuous_const
    rw [show equivClass Xh ys = ⋂ a, ⋂ b, {z | Xmat Xh z a b = Xmat Xh ys a b} by ext z; simp [equivClass, Matrix.ext_iff]]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (hcont a b) continuous_const
  obtain ⟨z₀, hz₀, hdist⟩ := hcl.exists_infDist_eq_dist ⟨ys, rfl⟩ yt
  have hcard : (rSet Xh z₀).card + (cSet Xh z₀).card ≤ 2 * (n + 1) := by have h1 := Finset.card_le_univ (rSet Xh z₀); have h2 := Finset.card_le_univ (cSet Xh z₀); simp only [Fintype.card_fin] at h1 h2; omega
  obtain ⟨zExt, hzExt, hle⟩ := ind_bound Xh ys yt hconn (2 * (n + 1)) z₀ hz₀ hcard
  exact (Metric.infDist_le_dist_of_mem hzExt).trans ((dist_eq_norm yt zExt).trans_le (hle.trans_eq (by rw [← dist_eq_norm, ← hdist])))
