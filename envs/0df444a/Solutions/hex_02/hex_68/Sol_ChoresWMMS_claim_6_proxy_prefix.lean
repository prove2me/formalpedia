-- Prove2me | solution 1 for ChoresWMMS.claim_6_proxy_prefix
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:19:26.624847+00:00
-- url     : https://prove2.me/submissions/fc5f2cfe-102d-4a66-9154-2dade4efa9c8

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS
namespace PP

open Finset

variable {n m : ℕ}

theorem groupWeight_pos (I : Instance (Fin n) (Fin m)) (hv : I.Valid) {q : ℕ} (h1 : 1 ≤ q)
    (hq : q ≤ numGroups I) : 0 < groupWeight I q := by
  unfold groupWeight
  rw [dif_pos ⟨h1, hq⟩]
  have hmem := Finset.orderEmbOfFin_mem (weightValues I) rfl
    ⟨numGroups I - q, by have := h1; have := hq; simp only [numGroups] at *; omega⟩
  unfold weightValues at hmem
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
  unfold weightValues
  rw [← ha]; exact hv.1 a

/-- On the block of group `q`, the proxy cost is exactly `w_q`. -/
theorem proxy_eq (I : Instance (Fin n) (Fin m)) (r q h L : ℕ) (hrq : r ≤ q)
    (hqk : q ≤ numGroups I) (hL : threshold I r = L)
    (hlo : q = r ∨ (L : ℝ) + ∑ s ∈ Ico r q, (groupSize I s : ℝ) < h)
    (hhi : (h : ℝ) ≤ L + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) :
    proxyCost I r h = groupWeight I q := by
  unfold proxyCost
  simp only
  have hmem : q ∈ (Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ)) := by
    simp only [mem_filter, mem_Icc]; rw [hL]; exact ⟨⟨hrq, hqk⟩, hhi⟩
  have hS : ((Icc r (numGroups I)).filter (fun q =>
      (h : ℝ) ≤ threshold I r + ∑ s ∈ Icc r q, (groupSize I s : ℝ))).Nonempty := ⟨q, hmem⟩
  rw [dif_pos hS]
  congr 1
  apply le_antisymm (Finset.min'_le _ q hmem)
  apply Finset.le_min'
  intro q' hq'
  simp only [mem_filter, mem_Icc] at hq'
  rw [hL] at hq'
  by_contra hc
  push Not at hc
  rcases hlo with h0 | h0
  · omega
  · have hsub : Icc r q' ⊆ Ico r q := by
      intro x hx; simp only [mem_Icc, mem_Ico] at hx ⊢; omega
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun s => (groupSize I s : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
    linarith [hq'.2]

/-- Beyond the last block the proxy cost vanishes. -/
theorem proxy_zero (I : Instance (Fin n) (Fin m)) (r h L : ℕ) (hL : threshold I r = L)
    (hh : (L : ℝ) + ∑ s ∈ Icc r (numGroups I), (groupSize I s : ℝ) < h) :
    proxyCost I r h = 0 := by
  unfold proxyCost
  simp only
  rw [dif_neg]
  rintro ⟨q', hq'⟩
  simp only [mem_filter, mem_Icc] at hq'
  rw [hL] at hq'
  have hsub : Icc r q' ⊆ Icc r (numGroups I) := Finset.Icc_subset_Icc le_rfl hq'.1.2
  have := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun s => (groupSize I s : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
  linarith [hq'.2]

theorem block_sum (I : Instance (Fin n) (Fin m)) (r L : ℕ) (hL : threshold I r = L) :
    ∀ q, r ≤ q → q ≤ numGroups I →
      ∑ h ∈ Ioc 0 (L + ∑ s ∈ Icc r q, groupSize I s), proxyCost I r h =
        (L : ℝ) * groupWeight I r + ∑ s ∈ Icc r q, groupTotal I s := by
  intro q hrq
  induction q, hrq using Nat.le_induction with
  | base =>
    intro hk
    rw [Finset.Icc_self, sum_singleton, sum_singleton]
    have hall : ∀ h ∈ Ioc 0 (L + groupSize I r), proxyCost I r h = groupWeight I r := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_eq I r r h L le_rfl hk hL (Or.inl rfl)
      rw [Icc_self, sum_singleton]
      exact_mod_cast hh.2
    rw [Finset.sum_congr rfl hall, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]
    unfold groupTotal; push_cast; ring
  | succ q hrq ih =>
    intro hk
    have ih' := ih (by omega)
    set S := ∑ s ∈ Icc r q, groupSize I s with hSdef
    have hS1 : ∑ s ∈ Icc r (q + 1), groupSize I s = S + groupSize I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hS2 : ∑ s ∈ Icc r (q + 1), groupTotal I s =
        ∑ s ∈ Icc r q, groupTotal I s + groupTotal I (q + 1) :=
      Finset.sum_Icc_succ_top (by omega) _
    have hidx : L + (S + groupSize I (q + 1)) = (L + S) + groupSize I (q + 1) := by ring
    rw [hS1, hS2, hidx]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (L + S)) (Nat.le_add_right _ _), ih']
    have hall : ∀ h ∈ Ioc (L + S) (L + S + groupSize I (q + 1)),
        proxyCost I r h = groupWeight I (q + 1) := by
      intro h hh
      simp only [mem_Ioc] at hh
      apply proxy_eq I r (q + 1) h L (by omega) hk hL
      · right
        have hico : Ico r (q + 1) = Icc r q := by
          ext x; simp only [mem_Ico, mem_Icc]; omega
        rw [hico]
        have : ((L + S : ℕ) : ℝ) < h := by exact_mod_cast hh.1
        push_cast at this; rw [hSdef] at this; push_cast at this; exact this
      · rw [Finset.sum_Icc_succ_top (by omega)]
        have : (h : ℝ) ≤ ((L + S + groupSize I (q + 1) : ℕ) : ℝ) := by exact_mod_cast hh.2
        push_cast at this
        rw [hSdef] at this
        push_cast at this
        linarith
    rw [Finset.sum_congr rfl hall, sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have hc : ((L + S + groupSize I (q + 1) - (L + S) : ℕ) : ℝ) = groupSize I (q + 1) := by
      congr 1; omega
    rw [hc]
    unfold groupTotal; ring


theorem groupWeight_strict (I : Instance (Fin n) (Fin m)) {q q' : ℕ} (h1 : 1 ≤ q) (hqq : q < q')
    (hq' : q' ≤ numGroups I) : groupWeight I q' < groupWeight I q := by
  unfold groupWeight
  rw [dif_pos ⟨by omega, hq'⟩, dif_pos ⟨h1, by omega⟩]
  apply (weightValues I).orderEmbOfFin rfl |>.strictMono
  show numGroups I - q' < numGroups I - q
  omega

theorem proxy_nonneg (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r h : ℕ) (hr1 : 1 ≤ r) :
    0 ≤ proxyCost I r h := by
  unfold proxyCost
  simp only
  split_ifs with hS
  · have hm := Finset.min'_mem _ hS
    simp only [mem_filter, mem_Icc] at hm
    exact (groupWeight_pos I hv (by omega) hm.1.2).le
  · exact le_refl 0

end PP
end ChoresWMMS

open ChoresWMMS ChoresWMMS.PP Finset in
theorem solution {n m : ℕ} (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (r p s : ℕ)
    (hr1 : 1 ≤ r) (hrp : r < p) (hpk : p ≤ numGroups I) (L : ℕ) (hL : threshold I r = L)
    (hs : proxyCost I r s = groupWeight I p) :
    ∑ q ∈ Ico 1 p, groupTotal I q ≤ proxySum I r 1 s := by
  set K := L + ∑ t ∈ Icc r (p - 1), groupSize I t with hK
  -- s lies beyond the block of group p - 1
  have hKs : K < s := by
    by_contra hc
    push Not at hc
    have hmem : p - 1 ∈ (Icc r (numGroups I)).filter (fun q =>
        (s : ℝ) ≤ threshold I r + ∑ t ∈ Icc r q, (groupSize I t : ℝ)) := by
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [hL]
      have : (s : ℝ) ≤ ((K : ℕ) : ℝ) := by exact_mod_cast hc
      rw [hK] at this; push_cast at this; exact this
    unfold proxyCost at hs
    simp only at hs
    rw [dif_pos ⟨p - 1, hmem⟩] at hs
    have hle := Finset.min'_le _ _ hmem
    have hm := Finset.min'_mem _ ⟨p - 1, hmem⟩
    simp only [mem_filter, mem_Icc] at hm
    have := groupWeight_strict I (by omega : 1 ≤ ((Icc r (numGroups I)).filter (fun q =>
        (s : ℝ) ≤ threshold I r + ∑ t ∈ Icc r q, (groupSize I t : ℝ))).min' ⟨p - 1, hmem⟩)
      (by omega : _ < p) hpk
    linarith
  have hIcc : Icc 1 s = Ioc 0 s := by ext x; simp only [mem_Icc, mem_Ioc]; omega
  unfold proxySum
  rw [hIcc, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le K) hKs.le,
    block_sum I r L hL (p - 1) (by omega) (by omega)]
  have hz : 0 ≤ ∑ h ∈ Ioc K s, proxyCost I r h :=
    Finset.sum_nonneg (fun h _ => proxy_nonneg I hv r h hr1)
  have hw := groupWeight_pos I hv hr1 (by omega : r ≤ numGroups I)
  have hLw : (L : ℝ) * groupWeight I r = ∑ j ∈ Ico 1 r, groupTotal I j := by
    unfold threshold at hL
    rw [← hL]; field_simp
  have hsplit : Ico 1 p = Ico 1 r ∪ Icc r (p - 1) := by
    ext x; simp only [mem_Icc, mem_Ico, mem_union]; omega
  have hdisj : Disjoint (Ico 1 r) (Icc r (p - 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, ← hLw]
  linarith
