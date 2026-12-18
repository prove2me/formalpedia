-- Prove2me | solution 1 for Kahana2026.turn_partition
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:19:22.723314+00:00
-- url     : https://prove2.me/submissions/d6cf4a05-555a-4d05-a959-0da961755ac3

import Theorems.hex_ea.hex_44.Thm_Kahana2026_rv_antitone
import Theorems.hex_80.hex_70.Thm_Kahana2026_target_range
import Theorems.hex_7b.hex_b4.Thm_Kahana2026_pre_rv_m
import Mathlib

open Finset Kahana2026

namespace TurnSelection

private def cut (S : Finset ℕ) (x : ℕ) := S ∩ range x

private lemma cut_mono (S : Finset ℕ) {x y : ℕ} (h : x ≤ y) : cut S x ⊆ cut S y :=
  inter_subset_inter (Subset.refl _) (range_mono h)

private lemma cut_all {S : Finset ℕ} {m : ℕ} (hs : S ⊆ range m) : cut S m = S :=
  inter_eq_left.mpr hs

private lemma cut_cut (S : Finset ℕ) (x t : ℕ) : cut (cut S x) t = cut S (min x t) := by
  ext k
  simp [cut]

private lemma cut_next {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    cut S (x+1) = insert x (cut S x) := by
  ext k
  simp only [cut, mem_inter, mem_range, mem_insert]
  by_cases h : k = x
  · simp [h, hx]
  · simp [h, show k < x+1 ↔ k < x by omega]

private lemma cut_skip {S : Finset ℕ} {x : ℕ} (hx : x ∉ S) : cut S (x+1) = cut S x := by
  ext k
  simp only [cut, mem_inter, mem_range]
  by_cases h : k = x
  · simp [h, hx]
  · rw [show k < x+1 ↔ k < x by omega]

private lemma cut_not (S : Finset ℕ) (x : ℕ) : x ∉ cut S x := by simp [cut]

-- Summation by parts turns prefix counts into value comparisons for every player.
private lemma layers (S : Finset ℕ) (v : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ cut S m, v k = (#(cut S m) : ℝ) * v m +
      ∑ j ∈ range m, (#(cut S (j+1)) : ℝ) * (v j - v (j+1)) := by
  induction m with
  | zero => simp [cut]
  | succ x ih =>
    rw [sum_range_succ]
    by_cases hx : x ∈ S
    · rw [cut_next hx, sum_insert (cut_not S x), card_insert_of_notMem (cut_not S x), ih]
      push_cast
      ring
    · rw [cut_skip hx, ih]
      ring

private lemma dominate {S T : Finset ℕ} {m b : ℕ} (hs : S ⊆ range m) (ht : T ⊆ range m)
    (h : ∀ x, #(cut S x) ≤ b * #(cut T x)) {v : ℕ → ℝ} (hv : Antitone v)
    (hn : ∀ k, 0 ≤ v k) : ∑ k ∈ S, v k ≤ (b : ℝ) * ∑ k ∈ T, v k := by
  have hc (x : ℕ) : (#(cut S x) : ℝ) ≤ (b : ℝ) * (#(cut T x) : ℝ) := by exact_mod_cast h x
  have a := layers S v m
  have d := layers T v m
  rw [cut_all hs] at a
  rw [cut_all ht] at d
  rw [a, d, mul_add, mul_sum]
  apply add_le_add
  · have hm := hc m
    rw [cut_all hs, cut_all ht] at hm
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (hn m)
  · apply sum_le_sum
    intro j _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc _) (sub_nonneg.mpr (hv (Nat.le_succ j)))

private lemma one_dominate {S T : Finset ℕ} {m : ℕ} (hs : S ⊆ range m) (ht : T ⊆ range m)
    (h : ∀ x, #(cut S x) ≤ #(cut T x)) {v : ℕ → ℝ} (hv : Antitone v)
    (hn : ∀ k, 0 ≤ v k) : ∑ k ∈ S, v k ≤ ∑ k ∈ T, v k := by
  simpa using dominate (b := 1) hs ht (by simpa using h) hv hn

private def heads (S : Finset ℕ) (b : ℕ) := S.filter fun k => b ∣ #(cut S k)

private lemma heads_sub (S : Finset ℕ) (b : ℕ) : heads S b ⊆ S := filter_subset _ _

private lemma counts (S : Finset ℕ) {b : ℕ} (hb : 0 < b) (t : ℕ) :
    #(cut S t) ≤ b * #(cut (heads S b) t) ∧ b * #(cut (heads S b) t) < #(cut S t) + b := by
  induction t with
  | zero => simp [cut, hb]
  | succ t ih =>
    by_cases ht : t ∈ S
    · rw [cut_next ht, card_insert_of_notMem (cut_not S t)]
      by_cases he : #(cut S t) = b * #(cut (heads S b) t)
      · have hm : t ∈ heads S b := mem_filter.mpr ⟨ht, _, he⟩
        rw [cut_next hm, card_insert_of_notMem (cut_not _ t), Nat.mul_succ]
        omega
      · have hm : t ∉ heads S b := by
          intro hm
          obtain ⟨j, hj⟩ := (mem_filter.mp hm).2
          apply he
          by_cases h : j < #(cut (heads S b) t)
          · have hh := Nat.mul_le_mul_left b (show j+1 ≤ #(cut (heads S b) t) from h)
            rw [Nat.mul_succ] at hh
            omega
          · have hh := Nat.mul_le_mul_left b (le_of_not_gt h)
            omega
        rw [cut_skip hm]
        omega
    · rw [cut_skip ht, cut_skip (show t ∉ heads S b from fun h => ht (heads_sub S b h))]
      exact ih

private lemma remaining_count {D S : Finset ℕ} (h : D ⊆ S) (t : ℕ) :
    #(cut (S \ D) t) + #(cut D t) = #(cut S t) := by
  have hs : cut D t ⊆ cut S t := inter_subset_inter h (Subset.refl _)
  have he : cut (S \ D) t = cut S t \ cut D t := by
    ext k
    simp only [cut, mem_inter, mem_sdiff]
    tauto
  rw [he, card_sdiff_add_card_eq_card hs]

private def Enough (S : Finset ℕ) (b n m : ℕ) : Prop :=
  ∀ j ≤ m / n, j * b ≤ #(cut S (j*n))

private lemma enough_next {S D : Finset ℕ} {b n m : ℕ} (h : Enough S (b+1) n m)
    (hd : D ⊆ heads S (b+1)) : Enough (S \ D) b n m := by
  intro j hj
  have h1 := h j hj
  have h2 := remaining_count (hd.trans (heads_sub _ _)) (j*n)
  have h3 : #(cut D (j*n)) ≤ #(cut (heads S (b+1)) (j*n)) :=
    card_le_card (inter_subset_inter hd (Subset.refl _))
  have h4 := (counts S (b := b+1) (Nat.succ_pos b) (j*n)).2
  by_cases h5 : #(cut (heads S (b+1)) (j*n)) ≤ j
  · rw [Nat.mul_succ] at h1
    omega
  · have h6 := Nat.mul_le_mul_left b (show j+1 ≤ #(cut (heads S (b+1)) (j*n)) by omega)
    rw [Nat.mul_succ, mul_comm b j] at h6
    rw [Nat.add_mul, one_mul] at h4
    omega

private lemma rrs_heads {S : Finset ℕ} {b n m : ℕ} (hs : S ⊆ range m) (hb : 0 < b)
    (hn : 0 < n) (h : Enough S b n m) {v : ℕ → ℝ} (hv : Antitone v) (hz : ∀ k, 0 ≤ v k) :
    rrsOf n m v ≤ ∑ k ∈ heads S b, v k := by
  let f := fun k : ℕ => (k+1)*n - 1
  have hf (k : ℕ) : f k + 1 = (k+1)*n := Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) hn)
  have inj : Function.Injective f := by
    intro j k he
    have hmul : (j+1)*n = (k+1)*n := by rw [← hf, ← hf k, he]
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hn hmul)
  have hsub : (range (m/n)).image f ⊆ range m := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [mem_range]
    have hle := (Nat.le_div_iff_mul_le hn).mp (show k+1 ≤ m/n from mem_range.mp hk)
    have := hf k
    omega
  unfold rrsOf
  change ∑ k ∈ range (m/n), v (f k) ≤ _
  rw [← sum_image inj.injOn]
  apply one_dominate hsub ((heads_sub _ _).trans hs) _ hv hz
  intro x
  have hsub' : cut ((range (m/n)).image f) x ⊆ (range #(cut (heads S b) x)).image f := by
    intro a ha
    obtain ⟨ha', hax⟩ := mem_inter.mp ha
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ha'
    refine mem_image.mpr ⟨k, mem_range.mpr ?_, rfl⟩
    have hle : (k+1)*n ≤ x := by rw [← hf]; exact mem_range.mp hax
    have hc := (h (k+1) (mem_range.mp hk)).trans (card_le_card (cut_mono S hle))
    have hbound := hc.trans (counts S hb x).1
    rw [mul_comm b] at hbound
    exact Nat.le_of_mul_le_mul_right hbound hb
  exact (card_le_card hsub').trans (card_image_le.trans (le_of_eq (card_range _)))

-- The new block heads strictly before the stopping rank cannot improve the failed test.
private lemma next_heads {S : Finset ℕ} {b m : ℕ} (hs : S ⊆ range m) (hb : 0 < b)
    (x : ℕ) {v : ℕ → ℝ} (hv : Antitone v) (hz : ∀ k, 0 ≤ v k) :
    ∑ k ∈ cut (heads (S \ cut (heads S (b+1)) (x+1)) b) x, v k ≤
      ∑ k ∈ cut (heads S (b+1)) x, v k := by
  let D := cut (heads S (b+1)) (x+1)
  have hd : D ⊆ S := inter_subset_left.trans (heads_sub _ _)
  refine one_dominate (m := m) (inter_subset_left.trans ((heads_sub _ _).trans
    (sdiff_subset.trans hs))) (inter_subset_left.trans ((heads_sub _ _).trans hs)) ?_ hv hz
  intro t
  change #(cut (cut (heads (S \ D) b) x) t) ≤ #(cut (cut (heads S (b+1)) x) t)
  rw [cut_cut, cut_cut]
  let y := min x t
  have hc := remaining_count hd y
  have he : cut D y = cut (heads S (b+1)) y := by
    unfold D
    rw [cut_cut, min_eq_right (show y ≤ x+1 from (min_le_left _ _).trans (Nat.le_succ x))]
  rw [he] at hc
  have h1 := (counts S (b := b+1) (Nat.succ_pos b) y).1
  rw [Nat.add_mul, one_mul] at h1
  have h2 := (counts (S \ D) hb y).2
  change #(cut (heads (S \ D) b) y) ≤ #(cut (heads S (b+1)) y)
  by_contra! hh
  have h3 := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hh)
  rw [Nat.mul_succ] at h3
  omega

variable {I : Type} [Fintype I] {m : ℕ}
  {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
  (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)

include hu in
private lemma nonneg (i : I) (k : ℕ) : 0 ≤ rv u i k := by
  have h := rv_antitone u hu i (show k ≤ k+m by omega)
  simpa [rv, show ¬ k+m < m by omega] using h

private lemma upper_prefix (i : I) (ht : rrsOf (Fintype.card I) m (rv u i) < tau u i)
    {h : ℕ} (hh : 1 ≤ h) (hm : h ≤ m) :
    pre (rv u i) h ≤ propShare u i + ((h : ℝ) - 1) * (propShare u i - tau u i) := by
  have htop : ¬ propShare u i ≤ rv u i 0 := by
    intro he
    simp [tau, targetOf, he] at ht
  rcases hh.eq_or_lt with h1 | h2
  · subst h
    simpa [pre] using (lt_of_not_ge htop).le
  have h2m : 2 ≤ m := h2.trans_le hm
  have he : tau u i = max (rrsOf (Fintype.card I) m (rv u i))
      ((Icc 2 m).inf' ⟨2, mem_Icc.mpr ⟨le_rfl, h2m⟩⟩ (ratio (rv u i) (propShare u i))) := by
    simp [tau, targetOf, htop, h2m]
  have hr : tau u i ≤ ratio (rv u i) (propShare u i) h := by
    rw [he] at ht ⊢
    exact max_le ((lt_max_iff.mp ht).resolve_left (lt_irrefl _) |>.le.trans
      (inf'_le _ (mem_Icc.mpr ⟨h2, hm⟩))) (inf'_le _ (mem_Icc.mpr ⟨h2, hm⟩))
  have hp : 0 < (h : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast h2)
  linarith [(le_div_iff₀ hp).mp hr]

include hu in
private lemma costly (i : I) (ht : rrsOf (Fintype.card I) m (rv u i) < tau u i)
    {S : Finset ℕ} (hs : S ⊆ range m) (b x : ℕ) (hx : x ∈ heads S (b+1))
    (hex : propShare u i < ∑ k ∈ cut (heads S (b+1)) (x+1), rv u i k) :
    (b : ℝ) * rv u i x ≤ (b+1 : ℝ) * (propShare u i - tau u i) := by
  let L := heads S (b+1)
  let D := cut L (x+1)
  let F := cut S (x+1)
  let k := #(cut L x)
  have hb := counts S (Nat.succ_pos b) x
  obtain ⟨j, hj⟩ := (mem_filter.mp hx).2
  have he : #(cut S x) = (b+1)*k := by
    change #(cut S x) ≤ (b+1)*k ∧ (b+1)*k < #(cut S x) + (b+1) at hb
    by_cases hjk : j < k
    · have h := Nat.mul_le_mul_left (b+1) (Nat.succ_le_of_lt hjk)
      rw [Nat.mul_succ] at h
      omega
    · have h := Nat.mul_le_mul_left (b+1) (le_of_not_gt hjk)
      omega
  have hf : #F = (b+1)*k + 1 := by
    unfold F
    rw [cut_next (heads_sub _ _ hx), card_insert_of_notMem (cut_not _ _), he]
  have hd : #D = k+1 := by
    unfold D
    rw [cut_next (show x ∈ L from hx), card_insert_of_notMem (cut_not _ _)]
  have hdf : D ⊆ F := inter_subset_inter (heads_sub _ _) (Subset.refl _)
  have hfs : F ⊆ range m := inter_subset_left.trans hs
  have hm : #F ≤ m := (card_le_card hfs).trans (le_of_eq (card_range _))
  have hval : ∑ a ∈ F, rv u i a ≤ pre (rv u i) #F := by
    refine one_dominate hfs (range_mono hm) ?_ (rv_antitone u hu i) (nonneg u hu i)
    intro t
    have hr : cut (range #F) t = range (min #F t) := by ext; simp [cut]
    rw [hr, card_range]
    exact le_min (card_le_card inter_subset_left)
      ((card_le_card inter_subset_right).trans (le_of_eq (card_range _)))
  have hpre := hval.trans (upper_prefix u i ht (by omega) hm)
  rw [hf] at hpre
  push_cast at hpre
  have hrest : ((b : ℝ)*k) * rv u i x ≤ ∑ a ∈ F \ D, rv u i a := by
    have hcard : #(F \ D) = b*k := by
      have hh := card_sdiff_add_card_eq_card hdf
      rw [hf, hd, Nat.succ_mul] at hh
      omega
    calc
      _ = ∑ _a ∈ F \ D, rv u i x := by simp [hcard]
      _ ≤ _ := sum_le_sum fun a ha => rv_antitone u hu i
        (Nat.le_of_lt_succ (mem_range.mp (mem_inter.mp (mem_sdiff.mp ha).1).2))
  change propShare u i < ∑ a ∈ D, rv u i a at hex
  have hstrict : (k : ℝ) * ((b : ℝ) * rv u i x) <
      (k : ℝ) * ((b+1 : ℝ) * (propShare u i - tau u i)) := by
    linarith only [hpre, hex, hrest, sum_sdiff hdf (f := rv u i)]
  by_contra! hbad
  exact hstrict.not_ge (mul_le_mul_of_nonneg_left hbad.le (Nat.cast_nonneg k))

variable [Nonempty I]

-- In the second case the reserve pays for the last head in each future assignment.
private def Reserve (W : Finset I) (S : Finset ℕ) (b : ℕ) (i : I) : Prop :=
  (b : ℝ) * propShare u i ≤ ∑ k ∈ S, rv u i k ∨
    ∃ x : ℕ, (b : ℝ) * tau u i + ((b : ℝ) - 1) * rv u i x ≤ ∑ k ∈ S, rv u i k ∧
      ∀ j ∈ W, (∑ k ∈ cut (heads S b) x, rv u j k) < tau u j

private def Safe (W : Finset I) (S : Finset ℕ) (b : ℕ) : Prop :=
  ∀ i ∈ W, rrsOf (Fintype.card I) m (rv u i) < tau u i → Reserve u W S b i

include hu in
private lemma full {W : Finset I} {S : Finset ℕ} {b : ℕ} (hb : 0 < b)
    (hs : S ⊆ range m) (he : Enough S b (Fintype.card I) m) (hr : Safe u W S b)
    (i : I) (hi : i ∈ W) : tau u i ≤ ∑ k ∈ heads S b, rv u i k := by
  have hv := rv_antitone u hu i
  have hn := nonneg u hu i
  rcases le_or_gt (tau u i) (rrsOf (Fintype.card I) m (rv u i)) with h | h
  · exact h.trans (rrs_heads hs hb Fintype.card_pos he hv hn)
  have hsum : (b : ℝ) * tau u i ≤ ∑ k ∈ S, rv u i k := by
    rcases hr i hi h with hp | ⟨x, hx, _⟩
    · exact (mul_le_mul_of_nonneg_left (target_range u hu i).2 (Nat.cast_nonneg _)).trans hp
    · exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr
        (show (1 : ℝ) ≤ b by exact_mod_cast hb)) (hn x))).trans hx
  exact le_of_mul_le_mul_left (hsum.trans
    (dominate hs ((heads_sub S b).trans hs) (fun t => (counts S hb t).1) hv hn))
    (by exact_mod_cast hb)

include hu in
private lemma safe_next {W W' : Finset I} {S : Finset ℕ} {b : ℕ}
    (hW : W' ⊆ W) (hs : S ⊆ range m) (hb : 0 < b) (hr : Safe u W S (b+1))
    (q : ℕ) (hwin : ∃ j ∈ W, tau u j ≤ ∑ k ∈ cut (heads S (b+1)) q, rv u j k)
    (hmin : ∀ t < q, ∀ j ∈ W, (∑ k ∈ cut (heads S (b+1)) t, rv u j k) < tau u j) :
    Safe u W' (S \ cut (heads S (b+1)) q) b := by
  let L := heads S (b+1)
  obtain ⟨j, hj, hjq⟩ := hwin
  intro i hi ht
  have hres := hr i (hW hi) ht
  have hp := (target_range u hu i).2
  have hnn : 0 ≤ propShare u i := by
    have h0 : 0 ≤ rrsOf (Fintype.card I) m (rv u i) := sum_nonneg fun _ _ => nonneg u hu i _
    exact h0.trans (ht.le.trans hp)
  have bound (y : ℕ) (hy : ∀ a ∈ W, (∑ k ∈ cut L y, rv u a k) < tau u a) : y < q := by
    by_contra! he
    exact (hy j hj).not_ge (hjq.trans (sum_le_sum_of_subset_of_nonneg (cut_mono L he)
      (fun k _ _ => nonneg u hu j k)))
  cases q with
  | zero =>
    left
    rcases hres with h | ⟨y, _, hy⟩
    · simp only [cut, range_zero, inter_empty, sdiff_empty, Nat.cast_add, Nat.cast_one] at h ⊢
      linarith
    · exact (Nat.not_lt_zero _ (bound y hy)).elim
  | succ x =>
    have hx : x ∈ L := by
      by_contra hn
      rw [cut_skip (show x ∉ heads S (b+1) from hn)] at hjq
      exact (hmin x (Nat.lt_succ_self x) j hj).not_ge hjq
    let D := cut L (x+1)
    have hd : D ⊆ S := inter_subset_left.trans (heads_sub _ _)
    have hsum : (∑ k ∈ S \ D, rv u i k) + ∑ k ∈ D, rv u i k = ∑ k ∈ S, rv u i k :=
      sum_sdiff hd
    have hpay : (∑ k ∈ D, rv u i k) < tau u i + rv u i x := by
      unfold D
      rw [cut_next hx, sum_insert (cut_not _ _), add_comm]
      exact add_lt_add_left (hmin x (Nat.lt_succ_self _) i (hW hi)) _
    have hfail (a : I) (ha : a ∈ W') : (∑ k ∈ cut (heads (S \ D) b) x, rv u a k) < tau u a :=
      (next_heads hs hb x (rv_antitone u hu a) (nonneg u hu a)).trans_lt
        (hmin x (Nat.lt_succ_self _) a (hW ha))
    change Reserve u W' (S \ D) b i
    rcases hres with h | ⟨y, h, hy⟩
    · push_cast at h
      rcases le_or_gt (∑ k ∈ D, rv u i k) (propShare u i) with hcheap | hex
      · left
        linarith only [h, hcheap, hsum]
      · refine Or.inr ⟨x, ?_, hfail⟩
        linarith only [h, hpay, hsum, costly u hu i ht hs b x hx hex]
    · refine Or.inr ⟨x, ?_, hfail⟩
      have hm := mul_le_mul_of_nonneg_left (rv_antitone u hu i
        (Nat.le_of_lt_succ (bound y hy))) (Nat.cast_nonneg (α := ℝ) b)
      push_cast at h
      linarith only [hm, h, hsum, hpay]

include hu in
private lemma assign (r : ℕ) (W : Finset I) (S : Finset ℕ) (hw : #W = r+1)
    (hs : S ⊆ range m) (he : Enough S (r+1) (Fintype.card I) m) (hr : Safe u W S (r+1)) :
    ∃ B : I → Finset ℕ, (∀ i ∈ W, B i ⊆ S) ∧
      (∀ i ∈ W, ∀ j ∈ W, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ k ∈ S, ∃ i ∈ W, k ∈ B i) ∧ ∀ i ∈ W, tau u i ≤ ∑ k ∈ B i, rv u i k := by
  classical
  induction r generalizing W S with
  | zero =>
    obtain ⟨a, ha⟩ := card_eq_one.mp hw
    refine ⟨fun _ => S, fun _ _ => Subset.refl _, ?_, ?_, ?_⟩
    · simp [ha]
    · exact fun _ hk => ⟨a, by simp [ha], hk⟩
    · intro i hi
      exact (full u hu (Nat.succ_pos _) hs he hr i hi).trans
        (sum_le_sum_of_subset_of_nonneg (heads_sub _ _) fun k _ _ => nonneg u hu i k)
  | succ r ih =>
    let L := heads S (r+1+1)
    have hls : L ⊆ S := heads_sub _ _
    have hex : ∃ q : ℕ, ∃ j ∈ W, tau u j ≤ ∑ k ∈ cut L q, rv u j k := by
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < #W by omega)
      exact ⟨m, j, hj, by rw [cut_all (hls.trans hs)]; exact full u hu (Nat.succ_pos _) hs he hr j hj⟩
    let q := Nat.find hex
    obtain ⟨a, ha, hval⟩ := Nat.find_spec hex
    let D := cut L q
    have hd : D ⊆ L := inter_subset_left
    have hds := hd.trans hls
    have hmin : ∀ t < q, ∀ j ∈ W, (∑ k ∈ cut L t, rv u j k) < tau u j := by
      intro t ht j hj
      exact lt_of_not_ge fun hh => Nat.find_min hex ht ⟨j, hj, hh⟩
    have hsafe := safe_next u hu (erase_subset a W) hs (Nat.succ_pos r) hr q
      ⟨a, ha, hval⟩ hmin
    obtain ⟨B, hsub, hdis, hcov, ht⟩ := ih (W.erase a) (S \ D)
      (by rw [card_erase_of_mem ha, hw]; omega) (sdiff_subset.trans hs) (enough_next he hd) hsafe
    let C := fun i => if i = a then D else B i
    have hc (i : I) (hi : i ∈ W) (hne : i ≠ a) : C i ⊆ S \ D := by
      simpa [C, hne] using hsub i (mem_erase.mpr ⟨hne, hi⟩)
    have hcd (i : I) (hi : i ∈ W) (hne : i ≠ a) : Disjoint (C i) (C a) := by
      rw [show C a = D by simp [C]]
      exact disjoint_left.mpr fun _ hk => (mem_sdiff.mp (hc i hi hne hk)).2
    refine ⟨C, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [C, h] using hds
      · exact (hc i hi h).trans sdiff_subset
    · intro i hi j hj hne
      by_cases h : i = a
      · subst i
        exact (hcd j hj hne.symm).symm
      by_cases g : j = a
      · subst j
        exact hcd i hi h
      simpa [C, h, g] using hdis i (mem_erase.mpr ⟨h, hi⟩) j (mem_erase.mpr ⟨g, hj⟩) hne
    · intro k hk
      by_cases h : k ∈ D
      · exact ⟨a, ha, by simpa [C] using h⟩
      obtain ⟨j, hj, hjk⟩ := hcov k (mem_sdiff.mpr ⟨hk, h⟩)
      exact ⟨j, (mem_erase.mp hj).2, by simpa [C, (mem_erase.mp hj).1] using hjk⟩
    · intro i hi
      by_cases h : i = a
      · subst i
        simpa [C, D, q] using hval
      · simpa [C, h] using ht i (mem_erase.mpr ⟨h, hi⟩)

end TurnSelection

open TurnSelection

theorem solution {I : Type} [Fintype I] [Nonempty I] {m : ℕ} [NeZero m]
    {A : Fin m → Type} [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)]
    (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a) :
    ∃ B : I → Finset ℕ, (∀ i, B i ⊆ range m) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ k < m, ∃ i, k ∈ B i) ∧ ∀ i, tau u i ≤ ∑ k ∈ B i, rv u i k := by
  classical
  have hn : 0 < Fintype.card I := Fintype.card_pos
  have he : Enough (range m) (Fintype.card I) (Fintype.card I) m := by
    intro j hj
    have h := (Nat.le_div_iff_mul_le hn).mp hj
    rw [cut, inter_eq_right.mpr (range_mono h), card_range]
  have hr : Safe u univ (range m) (Fintype.card I) := by
    intro i _ _
    left
    have hp : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [propShare, mul_div_cancel₀ _ hp, ← pre_rv_m u i]
    exact le_rfl
  have hcard : Fintype.card I - 1 + 1 = Fintype.card I := Nat.sub_add_cancel hn
  obtain ⟨B, hsub, hdis, hcov, hval⟩ := assign u hu (Fintype.card I - 1) univ (range m)
    (by rw [hcard, card_univ]) (Subset.refl _) (by rw [hcard]; exact he) (by rw [hcard]; exact hr)
  refine ⟨B, fun i => hsub i (mem_univ _), fun i j => hdis i (mem_univ _) j (mem_univ _),
    ?_, fun i => hval i (mem_univ _)⟩
  intro k hk
  obtain ⟨i, _, hi⟩ := hcov k (mem_range.mpr hk)
  exact ⟨i, hi⟩
