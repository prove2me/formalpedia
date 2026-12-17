-- Prove2me | solution 1 for OptDQI.lemma_E_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:26:20.820055+00:00
-- url     : https://prove2.me/submissions/2da71af5-63e7-4390-8d04-10e53480b69f

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

open OptDQI

namespace E4Aux

variable {k : ℕ}

/-- The quadratic form $Q(w) = \langle w_L, w_R\rangle$; `Sset k = {Q = 1}`, `Rset k = {Q = 0}`. -/
def Q (w : V k) : ZMod 2 := ip w.1 w.2

/-- The symmetric bilinear form $\omega(u,v) = \langle u_L, v_R\rangle + \langle v_L, u_R\rangle$. -/
def om (u v : V k) : ZMod 2 := ip u.1 v.2 + ip v.1 u.2

lemma ip_add_left (x x' y : Fin k → ZMod 2) : ip (x + x') y = ip x y + ip x' y := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_add_right (x y y' : Fin k → ZMod 2) : ip x (y + y') = ip x y + ip x y' := by
  simp [ip, mul_add, Finset.sum_add_distrib]

lemma ip_sub_left (x x' y : Fin k → ZMod 2) : ip (x - x') y = ip x y - ip x' y := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

lemma ip_sub_right (x y y' : Fin k → ZMod 2) : ip x (y - y') = ip x y - ip x y' := by
  simp [ip, mul_sub, Finset.sum_sub_distrib]

lemma Q_add (u v : V k) : Q (u + v) = Q u + Q v + om u v := by
  simp only [Q, om, Prod.fst_add, Prod.snd_add, ip_add_left, ip_add_right]
  ring

lemma om_add_left (u u' v : V k) : om (u + u') v = om u v + om u' v := by
  simp only [om, Prod.fst_add, Prod.snd_add, ip_add_left, ip_add_right]
  ring

lemma om_aff_left (x y z v : V k) : om (x - y + z) v = om x v - om y v + om z v := by
  simp only [om, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, ip_add_left,
    ip_add_right, ip_sub_left, ip_sub_right]
  ring

lemma two_zero : (2 : ZMod 2) = 0 := rfl

lemma zmod2_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

lemma one_add_one_z2 : (1 : ZMod 2) + 1 = 0 := rfl

lemma zero_ne_one_z2 : (0 : ZMod 2) ≠ 1 := by decide

lemma one_ne_zero_z2 : (1 : ZMod 2) ≠ 0 := by decide

lemma self_add (v : V k) : v + v = 0 := by
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  ext i <;> simp [h]

/-- Equation (E38): the four values of `Q` on a parallelogram sum to `ω(b,c)`. -/
lemma Q_four (y b c : V k) : Q y + Q (y + b) + Q (y + c) + Q (y + b + c) = om b c := by
  rw [Q_add y b, Q_add y c, Q_add (y + b) c, Q_add y b, om_add_left]
  linear_combination (2 * Q y + Q b + Q c + om y b + om y c) * two_zero

/-- `u ↦ Q(u + e₁) + Q(u + e₂)` is an affine function. -/
lemma F_aff (e₁ e₂ x y z : V k) :
    Q (x - y + z + e₁) + Q (x - y + z + e₂) =
      (Q (x + e₁) + Q (x + e₂)) - (Q (y + e₁) + Q (y + e₂)) + (Q (z + e₁) + Q (z + e₂)) := by
  rw [Q_add (x - y + z) e₁, Q_add (x - y + z) e₂, Q_add x e₁, Q_add x e₂, Q_add y e₁, Q_add y e₂,
    Q_add z e₁, Q_add z e₂, om_aff_left, om_aff_left]
  linear_combination (Q (x - y + z) - Q x + Q y - Q z) * two_zero

/-- The union of the two level sets `{u ∈ p + W : F u = c}` and `{u ∈ p + d + W : F u = c + 1}`
of an affine function `F`, as an affine subspace. -/
def lev2 (p d : V k) (W : Submodule (ZMod 2) (V k)) (F : V k → ZMod 2)
    (hF : ∀ x y z, F (x - y + z) = F x - F y + F z) (c : ZMod 2) :
    AffineSubspace (ZMod 2) (V k) where
  carrier := {u | ∃ τ : ZMod 2, u - p - τ • d ∈ W ∧ F u = c + τ}
  smul_vsub_vadd_mem' t u₁ u₂ u₃ h₁ h₂ h₃ := by
    obtain ⟨τ₁, h₁W, h₁F⟩ := h₁
    obtain ⟨τ₂, h₂W, h₂F⟩ := h₂
    obtain ⟨τ₃, h₃W, h₃F⟩ := h₃
    rcases zmod2_cases t with rfl | rfl
    · simp only [zero_smul, vsub_eq_sub, vadd_eq_add, zero_add]
      exact ⟨τ₃, h₃W, h₃F⟩
    · simp only [one_smul, vsub_eq_sub, vadd_eq_add]
      refine ⟨τ₁ - τ₂ + τ₃, ?_, ?_⟩
      · have he : u₁ - u₂ + u₃ - p - (τ₁ - τ₂ + τ₃) • d =
            (u₁ - p - τ₁ • d) - (u₂ - p - τ₂ • d) + (u₃ - p - τ₃ • d) := by
          rw [add_smul, sub_smul]; abel
        rw [he]
        exact W.add_mem (W.sub_mem h₁W h₂W) h₃W
      · rw [hF, h₁F, h₂F, h₃F]; ring

lemma mem_lev2 {p d : V k} {W : Submodule (ZMod 2) (V k)} {F : V k → ZMod 2}
    {hF : ∀ x y z, F (x - y + z) = F x - F y + F z} {c : ZMod 2} {u : V k} :
    u ∈ (lev2 p d W F hF c : Set (V k)) ↔
      (u - p ∈ W ∧ F u = c) ∨ (u - p - d ∈ W ∧ F u = c + 1) := by
  show (∃ τ : ZMod 2, u - p - τ • d ∈ W ∧ F u = c + τ) ↔ _
  constructor
  · rintro ⟨τ, hW, hFu⟩
    rcases zmod2_cases τ with rfl | rfl
    · left; exact ⟨by simpa using hW, by simpa using hFu⟩
    · right; exact ⟨by simpa using hW, by simpa using hFu⟩
  · rintro (⟨hW, hFu⟩ | ⟨hW, hFu⟩)
    · exact ⟨0, by simpa using hW, by simpa using hFu⟩
    · exact ⟨1, by simpa using hW, hFu⟩

lemma disjoint_lev2 {p d : V k} {W : Submodule (ZMod 2) (V k)} (hd : d ∉ W) {F : V k → ZMod 2}
    {hF : ∀ x y z, F (x - y + z) = F x - F y + F z} :
    Disjoint (lev2 p d W F hF 1 : Set (V k)) (lev2 p d W F hF 0 : Set (V k)) := by
  rw [Set.disjoint_left]
  intro u h1 h0
  rw [mem_lev2] at h1 h0
  have hdm : ∀ {x : V k}, x ∈ W → x - d ∈ W → False := fun hx hxd => by
    apply hd
    have := W.sub_mem hx hxd
    rwa [sub_sub_cancel] at this
  rcases h1 with ⟨h1W, h1F⟩ | ⟨h1W, h1F⟩ <;> rcases h0 with ⟨h0W, h0F⟩ | ⟨h0W, h0F⟩
  · rw [h1F] at h0F; exact absurd h0F (by decide)
  · exact hdm h1W h0W
  · exact hdm h0W h1W
  · rw [h1F] at h0F; exact absurd h0F (by decide)

lemma ncard_eq_sum {α : Type*} [Fintype α] (s : Set α) [DecidablePred (· ∈ s)] :
    s.ncard = ∑ u, if u ∈ s then 1 else 0 := by
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp

open Classical in
lemma ncard_lev2_inter (p d : V k) (W : Submodule (ZMod 2) (V k)) (hd : d ∉ W)
    (F : V k → ZMod 2) (hF : ∀ x y z, F (x - y + z) = F x - F y + F z) (c : ZMod 2)
    (T : Set (V k)) :
    ((lev2 p d W F hF c : Set (V k)) ∩ T).ncard =
      (∑ x, if x ∈ W ∧ F (p + x) = c ∧ p + x ∈ T then 1 else 0) +
      (∑ x, if x ∈ W ∧ F (p + d + x) = c + 1 ∧ p + d + x ∈ T then 1 else 0) := by
  rw [ncard_eq_sum]
  have hpt : ∀ u : V k, (if u ∈ (lev2 p d W F hF c : Set (V k)) ∩ T then 1 else 0) =
      (if u - p ∈ W ∧ F u = c ∧ u ∈ T then 1 else 0) +
      (if u - p - d ∈ W ∧ F u = c + 1 ∧ u ∈ T then 1 else 0) := by
    intro u
    have hmem : u ∈ (lev2 p d W F hF c : Set (V k)) ∩ T ↔
        (u - p ∈ W ∧ F u = c ∧ u ∈ T) ∨ (u - p - d ∈ W ∧ F u = c + 1 ∧ u ∈ T) := by
      rw [Set.mem_inter_iff, mem_lev2]
      tauto
    have hex : ¬ ((u - p ∈ W ∧ F u = c ∧ u ∈ T) ∧ (u - p - d ∈ W ∧ F u = c + 1 ∧ u ∈ T)) := by
      rintro ⟨⟨h1, -, -⟩, ⟨h2, -, -⟩⟩
      apply hd
      have := W.sub_mem h1 h2
      rwa [sub_sub_cancel] at this
    by_cases hA : u - p ∈ W ∧ F u = c ∧ u ∈ T
    · have hB : ¬ (u - p - d ∈ W ∧ F u = c + 1 ∧ u ∈ T) := fun hB => hex ⟨hA, hB⟩
      rw [if_pos (hmem.mpr (Or.inl hA)), if_pos hA, if_neg hB]
    · by_cases hB : u - p - d ∈ W ∧ F u = c + 1 ∧ u ∈ T
      · rw [if_pos (hmem.mpr (Or.inr hB)), if_neg hA, if_pos hB]
      · rw [if_neg (fun h => (hmem.mp h).elim hA hB), if_neg hA, if_neg hB]
  rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib]
  congr 1
  · rw [← Equiv.sum_comp (Equiv.addLeft p)]
    simp only [Equiv.coe_addLeft, add_sub_cancel_left]
  · rw [← Equiv.sum_comp (Equiv.addLeft (p + d))]
    simp only [Equiv.coe_addLeft]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have : p + d + x - p - d = x := by abel
    simp only [this]

open Classical in
lemma ncard_mk'_inter (q : V k) (W : Submodule (ZMod 2) (V k)) (T : Set (V k)) :
    ((AffineSubspace.mk' q W : Set (V k)) ∩ T).ncard = ∑ x, if x ∈ W ∧ q + x ∈ T then 1 else 0 := by
  rw [ncard_eq_sum, ← Equiv.sum_comp (Equiv.addLeft q)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Equiv.coe_addLeft, Set.mem_inter_iff, SetLike.mem_coe, AffineSubspace.mem_mk',
    vsub_eq_sub, add_sub_cancel_left]

open Classical in
lemma ncard_sub (W : Submodule (ZMod 2) (V k)) :
    (W : Set (V k)).ncard = ∑ x, if x ∈ W then 1 else 0 := by
  rw [ncard_eq_sum]
  rfl

/-- `|B₁| + |B₂| = 2|W|` for the two complementary level sets. -/
lemma card_sum_lev2 (p d : V k) (W : Submodule (ZMod 2) (V k)) (hd : d ∉ W)
    (F : V k → ZMod 2) (hF : ∀ x y z, F (x - y + z) = F x - F y + F z) :
    (lev2 p d W F hF 1 : Set (V k)).ncard + (lev2 p d W F hF 0 : Set (V k)).ncard =
      2 * (W : Set (V k)).ncard := by
  classical
  rw [← Set.inter_univ (lev2 p d W F hF 1 : Set (V k)),
    ← Set.inter_univ (lev2 p d W F hF 0 : Set (V k)),
    ncard_lev2_inter p d W hd F hF 1, ncard_lev2_inter p d W hd F hF 0, ncard_sub, Finset.mul_sum]
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hW : x ∈ W
  · rcases zmod2_cases (F (p + x)) with h1 | h1 <;> rcases zmod2_cases (F (p + d + x)) with h2 | h2 <;>
      simp [hW, h1, h2, one_add_one_z2, zero_ne_one_z2, one_ne_zero_z2]
  · simp [hW]

end E4Aux

open E4Aux in
theorem solution (k : ℕ) (hk : 1 ≤ k) (a b c : V k) (W : Submodule (ZMod 2) (V k))
    (hdisj : Pairwise fun i j : Fin 4 =>
      Disjoint (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] i : Set (V k))
        (![AffineSubspace.mk' a W, AffineSubspace.mk' (a + b) W, AffineSubspace.mk' (a + c) W,
          AffineSubspace.mk' (a + b + c) W] j : Set (V k))) :
    ∃ B₁ B₂ : AffineSubspace (ZMod 2) (V k),
      Disjoint (B₁ : Set (V k)) (B₂ : Set (V k)) ∧
      ((AffineSubspace.mk' a W : Set (V k)) ∩ Sset k).ncard +
          ((AffineSubspace.mk' (a + b) W : Set (V k)) ∩ Sset k).ncard +
          ((AffineSubspace.mk' (a + c) W : Set (V k)) ∩ Sset k).ncard +
          ((AffineSubspace.mk' (a + b + c) W : Set (V k)) ∩ Rset k).ncard =
        (B₁ : Set (V k)).ncard + 2 * ((B₂ : Set (V k)) ∩ Sset k).ncard ∧
      (B₁ : Set (V k)).ncard + (B₂ : Set (V k)).ncard = 2 * (W : Set (V k)).ncard := by
  classical
  have hS : ∀ u : V k, u ∈ Sset k ↔ Q u = 1 := fun u => Iff.rfl
  have hR : ∀ u : V k, u ∈ Rset k ↔ Q u = 0 := fun u => Iff.rfl
  have hbb : b + b = 0 := self_add b
  rw [ncard_mk'_inter, ncard_mk'_inter, ncard_mk'_inter, ncard_mk'_inter]
  rcases zmod2_cases (om b c) with hw | hw
  · -- `ω(b,c) = 0`: work on `(a + b + W) ⊔ (a + c + W)`
    have hd : c - b ∉ W := by
      intro hcb
      have h12 := hdisj (show (1 : Fin 4) ≠ 2 by decide)
      simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        at h12
      have hm1 : a + c ∈ (AffineSubspace.mk' (a + b) W : Set (V k)) := by
        simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
        have : a + c - (a + b) = c - b := by abel
        rw [this]; exact hcb
      exact Set.disjoint_left.mp h12 hm1 (AffineSubspace.self_mem_mk' _ _)
    set F : V k → ZMod 2 := fun u => Q u + Q (u + b) with hFdef
    have hF : ∀ x y z, F (x - y + z) = F x - F y + F z := by
      intro x y z
      have := F_aff 0 b x y z
      simpa only [hFdef, add_zero] using this
    refine ⟨lev2 (a + b) (c - b) W F hF 1, lev2 (a + b) (c - b) W F hF 0, disjoint_lev2 hd, ?_,
      card_sum_lev2 _ _ W hd F hF⟩
    rw [← Set.inter_univ (lev2 (a + b) (c - b) W F hF 1 : Set (V k)),
      ncard_lev2_inter _ _ W hd F hF 1, ncard_lev2_inter _ _ W hd F hF 0, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hn1 : a + b + (c - b) + x = a + c + x := by abel
    have hn2 : a + b + x + b = a + x := by
      rw [show a + b + x + b = a + x + (b + b) by abel, hbb, add_zero]
    have hn3 : a + c + x + b = a + b + c + x := by abel
    have hq : Q (a + x) + Q (a + b + x) + Q (a + c + x) + Q (a + b + c + x) = 0 := by
      have := Q_four (a + x) b c
      rw [hw] at this
      rw [show a + b + x = a + x + b by abel, show a + c + x = a + x + c by abel,
        show a + b + c + x = a + x + b + c by abel]
      exact this
    simp only [hFdef, hn1, hn2, hn3, hS, hR, Set.mem_univ, and_true]
    by_cases hW : x ∈ W
    · rcases zmod2_cases (Q (a + x)) with h1 | h1 <;>
      rcases zmod2_cases (Q (a + b + x)) with h2 | h2 <;>
      rcases zmod2_cases (Q (a + c + x)) with h3 | h3 <;>
      rcases zmod2_cases (Q (a + b + c + x)) with h4 | h4 <;>
      · rw [h1, h2, h3, h4] at hq
        first
          | exact absurd hq (by decide)
          | simp [hW, h1, h2, h3, h4, one_add_one_z2, zero_ne_one_z2, one_ne_zero_z2]
    · simp [hW]
  · -- `ω(b,c) = 1`: work on `(a + W) ⊔ (a + b + W)`
    have hd : b ∉ W := by
      intro hb
      have h01 := hdisj (show (0 : Fin 4) ≠ 1 by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h01
      have hm1 : a + b ∈ (AffineSubspace.mk' a W : Set (V k)) := by
        simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
        exact hb
      exact Set.disjoint_left.mp h01 hm1 (AffineSubspace.self_mem_mk' _ _)
    set F : V k → ZMod 2 := fun u => Q (u + b) + Q (u + c) with hFdef
    have hF : ∀ x y z, F (x - y + z) = F x - F y + F z := by
      intro x y z
      exact F_aff b c x y z
    refine ⟨lev2 a b W F hF 1, lev2 a b W F hF 0, disjoint_lev2 hd, ?_, card_sum_lev2 _ _ W hd F hF⟩
    rw [← Set.inter_univ (lev2 a b W F hF 1 : Set (V k)),
      ncard_lev2_inter _ _ W hd F hF 1, ncard_lev2_inter _ _ W hd F hF 0, mul_add, Finset.mul_sum,
      Finset.mul_sum]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    have hn1 : a + x + b = a + b + x := by abel
    have hn2 : a + x + c = a + c + x := by abel
    have hn3 : a + b + x + b = a + x := by
      rw [show a + b + x + b = a + x + (b + b) by abel, hbb, add_zero]
    have hn4 : a + b + x + c = a + b + c + x := by abel
    have hq : Q (a + x) + Q (a + b + x) + Q (a + c + x) + Q (a + b + c + x) = 1 := by
      have := Q_four (a + x) b c
      rw [hw] at this
      rw [show a + b + x = a + x + b by abel, show a + c + x = a + x + c by abel,
        show a + b + c + x = a + x + b + c by abel]
      exact this
    simp only [hFdef, hn1, hn2, hn3, hn4, hS, hR, Set.mem_univ, and_true]
    by_cases hW : x ∈ W
    · rcases zmod2_cases (Q (a + x)) with h1 | h1 <;>
      rcases zmod2_cases (Q (a + b + x)) with h2 | h2 <;>
      rcases zmod2_cases (Q (a + c + x)) with h3 | h3 <;>
      rcases zmod2_cases (Q (a + b + c + x)) with h4 | h4 <;>
      · rw [h1, h2, h3, h4] at hq
        first
          | exact absurd hq (by decide)
          | simp [hW, h1, h2, h3, h4, one_add_one_z2, zero_ne_one_z2, one_ne_zero_z2]
    · simp [hW]
