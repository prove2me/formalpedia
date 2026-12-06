-- Prove2me | solution 1 for ContinualCounting.eq_20_signal_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:20:19.856476+00:00
-- url     : https://prove2.me/submissions/c3175d41-296d-49fb-b15e-8d3db9e79152

import Mathlib
import Definitions.hex_9f.hex_20.Def_ContinualCounting_psi

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal

namespace CCMu
open ContinualCounting

/-- The index of the ancestor of leaf `i` at depth `k`. -/
def G (h : ℕ) (i : Fin (2 ^ h)) (k : ℕ) : ℕ := i.val / 2 ^ (h - k)

/-- The magnitude of `ψ^i_u` for `u` at depth `k`. -/
noncomputable def cc (h k : ℕ) : ℝ := (2 : ℝ) ^ (-((h : ℝ) / 2 - ((k / 2 : ℕ) : ℝ)) / 2)

lemma G_comp (h : ℕ) (i : Fin (2 ^ h)) (k k' : ℕ) (hk : k ≤ k') (hk' : k' ≤ h) :
    G h i k' / 2 ^ (k' - k) = G h i k := by
  unfold G
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

lemma G_succ (h : ℕ) (i : Fin (2 ^ h)) (k : ℕ) (hk : k < h) :
    G h i k = G h i (k + 1) / 2 := by
  have := G_comp h i k (k + 1) (by omega) (by omega)
  rw [show k + 1 - k = 1 by omega, pow_one] at this
  exact this.symm

lemma G_zero (h : ℕ) (i : Fin (2 ^ h)) : G h i 0 = 0 := by
  unfold G
  rw [Nat.sub_zero]
  exact Nat.div_eq_of_lt i.isLt

lemma G_top (h : ℕ) (i : Fin (2 ^ h)) : G h i h = i.val := by
  unfold G
  simp

lemma G_lt (h : ℕ) (i : Fin (2 ^ h)) (k : ℕ) (hk : k ≤ h) : G h i k < 2 ^ k := by
  unfold G
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  rw [show k + (h - k) = h by omega]
  exact i.isLt

lemma psi_eval (h : ℕ) (i : Fin (2 ^ h)) (k m : ℕ) (hk : k < h) :
    psi h i (some (k, m)) =
      if m = G h i k then (if G h i (k + 1) % 2 = 0 then -cc h k else cc h k) else 0 := by
  have hk1 : k + 1 ≤ h := hk
  have h1 := G_succ h i k hk
  have hx : G h i (k + 1) = i.val / 2 ^ (h - (k + 1)) := rfl
  simp only [psi, IsUnder, left, right, cc, hk1, true_and]
  by_cases hm : m = G h i k
  · rw [if_pos hm]
    rcases Nat.mod_two_eq_zero_or_one (G h i (k + 1)) with hp | hp
    · rw [if_pos hp, if_pos (show i.val / 2 ^ (h - (k + 1)) = 2 * m by omega)]
    · rw [if_neg (show ¬ (G h i (k + 1) % 2 = 0) by omega),
        if_neg (show ¬ (i.val / 2 ^ (h - (k + 1)) = 2 * m) by omega),
        if_pos (show i.val / 2 ^ (h - (k + 1)) = 2 * m + 1 by omega)]
  · rw [if_neg hm, if_neg (show ¬ (i.val / 2 ^ (h - (k + 1)) = 2 * m) by omega),
      if_neg (show ¬ (i.val / 2 ^ (h - (k + 1)) = 2 * m + 1) by omega)]

lemma leaf_bits (h : ℕ) (s : Fin (h / 2) → Bool) (i : Fin (2 ^ h)) (hi : i ∈ leavesTs h s) :
    ∀ j : Fin (h / 2), 2 * j.val + 2 ≤ h →
      (i.val / 2 ^ (h - (2 * j.val + 2))) % 2 = (if s j then 1 else 0) := by
  unfold leavesTs at hi
  rw [Finset.mem_filter] at hi
  exact hi.2.2


lemma anc_inTs (h : ℕ) (s : Fin (h / 2) → Bool) (i : Fin (2 ^ h)) (hi : i ∈ leavesTs h s)
    (k : ℕ) (hk : k ≤ h) : InTs h s (k, G h i k) := by
  have hbits := leaf_bits h s i hi
  unfold InTs IsNode
  refine ⟨⟨hk, G_lt h i k hk⟩, ?_⟩
  intro j hj
  simp only at hj ⊢
  rw [G_comp h i (2 * j.val + 2) k hj hk]
  exact hbits j (by omega)

lemma child_inTs (h : ℕ) (s : Fin (h / 2) → Bool) (k m b : ℕ) (hk : k < h) (hb : b < 2) :
    InTs h s (k + 1, 2 * m + b) ↔
      InTs h s (k, m) ∧ ∀ j : Fin (h / 2), 2 * j.val + 2 = k + 1 → b = (if s j then 1 else 0) := by
  unfold InTs IsNode
  simp only
  have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have hdiv : ∀ e : ℕ, (2 * m + b) / 2 ^ (e + 1) = m / 2 ^ e := by
    intro e
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (2 * m + b) / 2 = m by omega]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · intro j hj
      have := h3 j (by omega)
      rw [show k + 1 - (2 * j.val + 2) = (k - (2 * j.val + 2)) + 1 by omega, hdiv] at this
      exact this
    · intro j hj
      have := h3 j (by omega)
      rw [show k + 1 - (2 * j.val + 2) = 0 by omega, pow_zero, Nat.div_one] at this
      split_ifs at this ⊢ <;> omega
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro j hj
    rcases Nat.lt_or_ge (2 * j.val + 2) (k + 1) with hlt | hge
    · rw [show k + 1 - (2 * j.val + 2) = (k - (2 * j.val + 2)) + 1 by omega, hdiv]
      exact h3 j (by omega)
    · rw [show k + 1 - (2 * j.val + 2) = 0 by omega, pow_zero, Nat.div_one]
      have := h4 j (by omega)
      split_ifs at this ⊢ <;> omega

lemma cnt_eq (h : ℕ) (hev : h % 2 = 0) (s : Fin (h / 2) → Bool) :
    ∀ r k m, k + r = h →
      ((leavesTs h s).filter (fun i => G h i k = m)).card =
        if InTs h s (k, m) then 2 ^ ((h - k) / 2) else 0 := by
  intro r
  induction r with
  | zero =>
    intro k m hkr
    have hk : k = h := by omega
    subst hk
    simp only [G_top, Nat.sub_self, Nat.zero_div, pow_zero]
    split_ifs with hin
    · rw [Finset.card_eq_one]
      have hm : m < 2 ^ k := hin.1.2
      refine ⟨⟨m, hm⟩, ?_⟩
      ext i
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hi⟩; exact Fin.ext hi
      · rintro rfl
        refine ⟨?_, rfl⟩
        unfold leavesTs
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hin⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi heq
      apply hin
      rw [← heq]
      unfold leavesTs at hi
      rw [Finset.mem_filter] at hi
      exact hi.2
  | succ r ih =>
    intro k m hkr
    have hk : k < h := by omega
    have hsplit : (leavesTs h s).filter (fun i => G h i k = m) =
        (leavesTs h s).filter (fun i => G h i (k + 1) = 2 * m + 0) ∪
          (leavesTs h s).filter (fun i => G h i (k + 1) = 2 * m + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      have := G_succ h i k hk
      constructor
      · rintro ⟨hi, he⟩
        rcases Nat.mod_two_eq_zero_or_one (G h i (k + 1)) with hp | hp
        · exact Or.inl ⟨hi, by omega⟩
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (⟨hi, he⟩ | ⟨hi, he⟩) <;> exact ⟨hi, by omega⟩
    have hdisj : Disjoint ((leavesTs h s).filter (fun i => G h i (k + 1) = 2 * m + 0))
        ((leavesTs h s).filter (fun i => G h i (k + 1) = 2 * m + 1)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih (k + 1) (2 * m + 0) (by omega),
      ih (k + 1) (2 * m + 1) (by omega)]
    by_cases hin : InTs h s (k, m)
    · rw [if_pos hin]
      by_cases hkev : k % 2 = 0
      · rw [if_pos ((child_inTs h s k m 0 hk (by norm_num)).2
            ⟨hin, fun j hj => absurd hj (by omega)⟩),
          if_pos ((child_inTs h s k m 1 hk (by norm_num)).2
            ⟨hin, fun j hj => absurd hj (by omega)⟩)]
        rw [show (h - k) / 2 = (h - (k + 1)) / 2 + 1 by omega, pow_succ]
        ring
      · have hj0 : (k - 1) / 2 < h / 2 := by omega
        have huniq : ∀ j : Fin (h / 2), 2 * j.val + 2 = k + 1 → j = ⟨(k - 1) / 2, hj0⟩ :=
          fun j hj => Fin.ext (by simp only; omega)
        have hj0e : 2 * (⟨(k - 1) / 2, hj0⟩ : Fin (h / 2)).val + 2 = k + 1 := by
          simp only; omega
        rw [show (h - k) / 2 = (h - (k + 1)) / 2 by omega]
        cases hs : s ⟨(k - 1) / 2, hj0⟩
        · rw [if_pos ((child_inTs h s k m 0 hk (by norm_num)).2
              ⟨hin, fun j hj => by rw [huniq j hj, hs]; simp⟩),
            if_neg (fun hc => by
              have := ((child_inTs h s k m 1 hk (by norm_num)).1 hc).2 _ hj0e
              rw [hs] at this; simp at this)]
          simp
        · rw [if_neg (fun hc => by
              have := ((child_inTs h s k m 0 hk (by norm_num)).1 hc).2 _ hj0e
              rw [hs] at this; simp at this),
            if_pos ((child_inTs h s k m 1 hk (by norm_num)).2
              ⟨hin, fun j hj => by rw [huniq j hj, hs]; simp⟩)]
          simp
    · rw [if_neg hin, if_neg (fun hc => hin ((child_inTs h s k m 0 hk (by norm_num)).1 hc).1),
        if_neg (fun hc => hin ((child_inTs h s k m 1 hk (by norm_num)).1 hc).1)]

lemma prod_eval (h : ℕ) (s : Fin (h / 2) → Bool) (J : Finset ℕ) (Js : ℕ → Finset Node)
    (i : Fin (2 ^ h)) (hi : i ∈ leavesTs h s) (d m : ℕ) (hd : d < h / 2) :
    psi h i (some (2 * d, m)) * mu h s J Js i (some (2 * d, m)) =
      if d ∈ J ∧ (2 * d, m) ∈ Js d ∧
          G h i (2 * d + 1) = 2 * m + (if letter s d then 0 else 1)
      then -(cc h (2 * d) * (2 : ℝ) ^ (-(d : ℝ) / 2)) else 0 := by
  have hd2 : 2 * d / 2 = d := by omega
  have hpar := leaf_bits h s i hi ⟨d, hd⟩ (by simp only; omega)
  simp only at hpar
  have g1 := G_succ h i (2 * d) (by omega)
  have g2 := G_succ h i (2 * d + 1) (by omega)
  have hx : G h i (2 * d + 1 + 1) = i.val / 2 ^ (h - (2 * d + 1 + 1)) := rfl
  have hx2 : i.val / 2 ^ (h - (2 * d + 2)) = i.val / 2 ^ (h - (2 * d + 1 + 1)) := rfl
  have hlet : letter s d = s ⟨d, hd⟩ := by simp [letter, hd]
  have hle : 2 * d + 1 + 1 ≤ h := by omega
  have hpar' : G h i (2 * d + 1 + 1) % 2 = if s ⟨d, hd⟩ then 1 else 0 := hpar
  have hmu : mu h s J Js i (some (2 * d, m)) =
      if d ∈ J ∧ (2 * d, m) ∈ Js d then
        (if s ⟨d, hd⟩ then
          (2 : ℝ) ^ (-(d : ℝ) / 2) * (if G h i (2 * d + 1 + 1) = 2 * (2 * m) + 1 then 1 else 0)
        else
          -(2 : ℝ) ^ (-(d : ℝ) / 2) * (if G h i (2 * d + 1 + 1) = 2 * (2 * m + 1) then 1 else 0))
      else 0 := by
    simp only [mu, IsUnder, left, right, hd2, hlet, hle, true_and]
    rfl
  rw [psi_eval h i (2 * d) m (by omega), hmu, hlet]
  by_cases hJ : d ∈ J ∧ (2 * d, m) ∈ Js d
  · rw [if_pos hJ]
    simp only [hJ.1, hJ.2, true_and]
    cases hs : s ⟨d, hd⟩ <;> simp only [hs, if_true, if_false, Bool.false_eq_true] at hpar' ⊢ <;>
      split_ifs <;> first | (exfalso; omega) | ring1
  · rw [if_neg hJ, mul_zero, if_neg (fun hc => hJ ⟨hc.1, hc.2.1⟩)]

lemma geo (e : ℕ) : ∑ d ∈ Finset.range e, (2 : ℝ) ^ d = 2 ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring


theorem main {h : ℕ} (hh : 4 ∣ h) (s : Fin (h / 2) → Bool) (J : Finset ℕ)
    (Js : ℕ → Finset Node) (hJ : Admissible h s J Js) :
    (2 : ℝ) ^ (-8 : ℤ) * (h : ℝ) ^ 2 ≤
      ∑ i ∈ leavesTs h s, attackInner h s (psi h i) (mu h s J Js i) ^ 2 := by
  obtain ⟨hJr, hJc, hJd⟩ := hJ
  obtain ⟨q, hq4⟩ := hh
  have hev : h % 2 = 0 := by omega
  have hn : h / 2 = 2 * q := by omega
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    have h0 : (h : ℝ) = 0 := by rw [hq4]; simp
    rw [h0]
    norm_num
    exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  -- the common magnitude of the nonzero terms
  have hκ : ∀ d : ℕ, cc h (2 * d) * (2 : ℝ) ^ (-(d : ℝ) / 2) = ((2 : ℝ) ^ q)⁻¹ := by
    intro d
    simp only [cc]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 2 * d / 2 = d by omega, hq4]
    push_cast
    rw [show -(4 * (q : ℝ) / 2 - (d : ℝ)) / 2 + -(d : ℝ) / 2 = -(q : ℝ) by ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
  set b : ℕ → ℕ := fun d => if letter s d then 0 else 1 with hbdef
  set N : Fin (2 ^ h) → ℝ := fun i => ∑ d ∈ J, ∑ u ∈ Js d,
    (if G h i (2 * d + 1) = 2 * u.2 + b d then (1 : ℝ) else 0) with hNdef
  have hmemJ : ∀ d ∈ J, ∀ u ∈ Js d, u = (2 * d, u.2) ∧ InTs h s u ∧ d < h / 2 := by
    intro d hd u hu
    have hu' := (hJd d hd).1 hu
    unfold evenLevel at hu'
    rw [Finset.mem_filter] at hu'
    have := Finset.mem_range.1 (hJr hd)
    refine ⟨Prod.ext hu'.2.2 rfl, hu'.2.1, this⟩
  -- the inner product
  have hinner : ∀ i ∈ leavesTs h s,
      attackInner h s (psi h i) (mu h s J Js i) = -((2 : ℝ) ^ q)⁻¹ * N i := by
    intro i hi
    unfold attackInner
    rw [Finset.sum_insertNone]
    have hnone : mu h s J Js i none = 0 := rfl
    rw [hnone, mul_zero, zero_add]
    have hsub : J.biUnion Js ⊆ outputNodes h s := by
      intro u hu
      rw [Finset.mem_biUnion] at hu
      obtain ⟨d, hd, hu⟩ := hu
      have hu' := (hJd d hd).1 hu
      have hdr := Finset.mem_range.1 (hJr hd)
      unfold evenLevel at hu'
      rw [Finset.mem_filter] at hu'
      rw [outputNodes, Finset.mem_filter]
      exact ⟨hu'.1, hu'.2.1, ⟨d, hu'.2.2⟩, by omega⟩
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_biUnion]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        obtain ⟨hu1, _, hdr⟩ := hmemJ d hd u hu
        rw [hu1, prod_eval h s J Js i hi d u.2 hdr, ← hu1, hκ d]
        simp only [hbdef]
        by_cases hc : G h i (2 * d + 1) = 2 * u.2 + (if letter s d then 0 else 1)
        · rw [if_pos ⟨hd, hu1 ▸ hu, hc⟩, if_pos hc]; ring
        · rw [if_neg (fun hc' => hc hc'.2.2), if_neg hc]; ring
      · intro d1 hd1 d2 hd2 hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu1 hu2
        have e1 := (hmemJ d1 hd1 u hu1).1
        have e2 := (hmemJ d2 hd2 u hu2).1
        apply hne
        have := congrArg Prod.fst (e1.symm.trans e2)
        simp only at this
        omega
    · intro u _ hnot
      have hc : ¬ (u.1 / 2 ∈ J ∧ u ∈ Js (u.1 / 2)) := by
        rintro ⟨h1, h2⟩
        exact hnot (Finset.mem_biUnion.2 ⟨_, h1, h2⟩)
      have : mu h s J Js i (some u) = 0 := by simp [mu, hc]
      rw [this, mul_zero]
  -- counting
  have hcnt : ∀ d ∈ J, ∀ u ∈ Js d,
      ((leavesTs h s).filter (fun i => G h i (2 * d + 1) = 2 * u.2 + b d)).card
        = 2 ^ (2 * q - d - 1) := by
    intro d hd u hu
    obtain ⟨hu1, hin, hdr⟩ := hmemJ d hd u hu
    have hbl : b d < 2 := by simp only [hbdef]; split_ifs <;> omega
    rw [cnt_eq h hev s (h - (2 * d + 1)) (2 * d + 1) (2 * u.2 + b d) (by omega)]
    rw [if_pos ((child_inTs h s (2 * d) u.2 (b d) (by omega) hbl).2
      ⟨by rw [← hu1]; exact hin, fun j hj => absurd hj (by omega)⟩)]
    congr 1
    omega
  have hL : (leavesTs h s).card = 2 ^ (2 * q) := by
    have := cnt_eq h hev s h 0 0 (by omega)
    have hf : (leavesTs h s).filter (fun i => G h i 0 = 0) = leavesTs h s :=
      Finset.filter_true_of_mem (fun i _ => G_zero h i)
    rw [hf] at this
    rw [this, if_pos]
    · rw [show (h - 0) / 2 = 2 * q by omega]
    · unfold InTs IsNode
      refine ⟨⟨Nat.zero_le _, by norm_num⟩, fun j hj => absurd hj (by simp only; omega)⟩
  have hsumN : ∑ i ∈ leavesTs h s, N i =
      ((∑ d ∈ J, ∑ u ∈ Js d, 2 ^ (2 * q - d - 1) : ℕ) : ℝ) := by
    simp only [hNdef]
    rw [Finset.sum_comm]
    push_cast
    apply Finset.sum_congr rfl
    intro d hd
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_boole, hcnt d hd u hu]
    push_cast
    ring
  have hbound : q * 2 ^ (2 * q - 2) ≤ ∑ d ∈ J, ∑ u ∈ Js d, 2 ^ (2 * q - d - 1) := by
    have hJq : J.card = q := by rw [hJc]; omega
    rw [← hJq, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro d hd
    obtain ⟨_, hd0, hdpos⟩ := hJd d hd
    have hdr := Finset.mem_range.1 (hJr hd)
    rw [Finset.sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · rw [hd0 h0, Finset.card_singleton, one_mul, h0]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    · rw [hdpos hpos, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Cauchy–Schwarz
  have hCS := sq_sum_le_card_mul_sum_sq (s := leavesTs h s) (f := N)
  rw [hL, hsumN] at hCS
  have hsq : ∑ i ∈ leavesTs h s, attackInner h s (psi h i) (mu h s J Js i) ^ 2 =
      (((2 : ℝ) ^ q)⁻¹) ^ 2 * ∑ i ∈ leavesTs h s, N i ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hinner i hi]
    ring
  rw [hsq]
  set A := ∑ i ∈ leavesTs h s, N i ^ 2
  set P : ℝ := (2 : ℝ) ^ (2 * q - 2) with hP
  have hQ : ((2 : ℝ) ^ q) ^ 2 = 4 * P := by
    rw [← pow_mul, hP, show q * 2 = (2 * q - 2) + 2 by omega, pow_add]
    norm_num
    ring
  have hPpos : 0 < P := by positivity
  have hb' : (q : ℝ) * P ≤ ((∑ d ∈ J, ∑ u ∈ Js d, 2 ^ (2 * q - d - 1) : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hbound
    push_cast at this ⊢
    simpa [hP] using this
  have hCS' : ((q : ℝ) * P) ^ 2 ≤ 4 * P * A := by
    have h1 : ((q : ℝ) * P) ^ 2 ≤ ((∑ d ∈ J, ∑ u ∈ Js d, 2 ^ (2 * q - d - 1) : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hb' 2
    have h2 : ((2 ^ (2 * q) : ℕ) : ℝ) = 4 * P := by
      push_cast
      rw [pow_mul', ← hQ]
    rw [h2] at hCS
    linarith
  have hA : (q : ℝ) ^ 2 * P ≤ 4 * A := by
    have : P * ((q : ℝ) ^ 2 * P) ≤ P * (4 * A) := by nlinarith
    exact le_of_mul_le_mul_left this hPpos
  rw [inv_pow, hQ, hq4]
  push_cast
  rw [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num]
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  nlinarith

end CCMu

open ContinualCounting in
theorem solution {h : ℕ} (hh : 4 ∣ h) (s : Fin (h / 2) → Bool) (J : Finset ℕ)
    (Js : ℕ → Finset Node) (hJ : Admissible h s J Js) :
    (2 : ℝ) ^ (-8 : ℤ) * (h : ℝ) ^ 2 ≤
      ∑ i ∈ leavesTs h s, attackInner h s (psi h i) (mu h s J Js i) ^ 2 :=
  CCMu.main hh s J Js hJ

#print axioms solution
