-- Prove2me | solution 1 for CoordBoundaries.Throughput.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:26.708167+00:00
-- url     : https://prove2.me/submissions/e6391dd1-365d-4218-9edb-bea94a9a70f8

import Mathlib
import Definitions.hex_65.hex_ba.Def_CoordBoundaries_Throughput_Rounding

open Classical

namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)

theorem L33_mem_outcomes {ω : Tuple I P} (h : ω ∈ outcomes P K) (B : Fin P.len) :
    ω B ∈ P.configs K B := Fintype.mem_piFinset.mp h B

theorem L33_y_nonneg (j : Fin I.n) (k : Fin P.len) : 0 ≤ s.y j k :=
  Finset.sum_nonneg fun C _ => s.x_nonneg k C

theorem L33_yN_nonneg (j : Fin I.n) (t : ℕ) : 0 ≤ s.yN j t := by
  unfold yN; split_ifs
  · exact s.L33_y_nonneg j _
  · exact le_refl 0

theorem L33_sum_ite_eq (j : Fin I.n) (t : ℕ) :
    ∑ k : Fin P.len, (if (k : ℕ) = t then s.y j k else 0) = s.yN j t := by
  unfold yN
  by_cases ht : t < P.len
  · rw [dif_pos ht, Finset.sum_eq_single ⟨t, ht⟩]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg ht]; apply Finset.sum_eq_zero; intro k _; rw [if_neg]; intro h; exact ht (h ▸ k.2)

theorem L33_yj_split (j : Fin I.n) (t₁ t₂ : ℕ) (h : t₁ ≠ t₂) :
    s.yj j = s.yN j t₁ + s.yN j t₂ +
      ∑ k ∈ Finset.univ.filter (fun k : Fin P.len => (k : ℕ) ≠ t₁ ∧ (k : ℕ) ≠ t₂), s.y j k := by
  rw [← s.L33_sum_ite_eq j t₁, ← s.L33_sum_ite_eq j t₂, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  unfold yj
  apply Finset.sum_congr rfl
  intro k _
  by_cases h1 : (k : ℕ) = t₁
  · have h2 : (k : ℕ) ≠ t₂ := fun h2 => h (h1 ▸ h2)
    rw [if_pos h1, if_neg h2, if_neg (fun hc => hc.1 h1)]; ring
  · by_cases h2 : (k : ℕ) = t₂
    · rw [if_neg h1, if_pos h2, if_neg (fun hc => hc.2 h2)]; ring
    · rw [if_neg h1, if_neg h2, if_pos ⟨h1, h2⟩]; ring

theorem L33_yj_global (j : Fin I.n) (hg : P.IsGlobal j) : s.yj j = s.a j + s.b j + s.z j :=
  s.L33_yj_split j _ _ hg

theorem L33_z_nonneg (j : Fin I.n) : 0 ≤ s.z j :=
  Finset.sum_nonneg fun k _ => s.L33_y_nonneg j k

theorem L33_ab (j : Fin I.n) (hg : P.IsGlobal j) :
    0 ≤ s.a j ∧ 0 ≤ s.b j ∧ s.a j + s.b j ≤ 1 := by
  have h1 := s.L33_yj_global j hg
  have h2 : s.yj j ≤ 1 := s.job_le j
  have := s.L33_z_nonneg j
  exact ⟨s.L33_yN_nonneg _ _, s.L33_yN_nonneg _ _, by linarith⟩

theorem L33_e_nonneg (j : Fin I.n) (hg : P.IsGlobal j) : 0 ≤ s.e j := by
  obtain ⟨ha, hb, hab⟩ := s.L33_ab j hg
  unfold e
  nlinarith [sq_nonneg (s.a j - s.b j)]

theorem L33_y_local_zero (j : Fin I.n) (hj : P.IsLocal j) (k : Fin P.len) (hk : (k : ℕ) ≠ P.BL j) :
    s.y j k = 0 := by
  unfold y
  apply Finset.sum_eq_zero
  intro C hC
  rw [Finset.mem_filter] at hC
  have hcfg := hC.1
  unfold Partition.configs at hcfg
  rw [Finset.mem_filter] at hcfg
  have hel := hcfg.2.2.1 j hC.2
  rcases hel with ⟨_, h⟩ | ⟨hg, _⟩
  · exact absurd h hk
  · exact (hg hj).elim

theorem L33_yj_local (j : Fin I.n) (hj : P.IsLocal j) : s.yj j = s.yN j (P.BL j) := by
  rw [← s.L33_sum_ite_eq]; unfold yj; apply Finset.sum_congr rfl; intro k _
  split_ifs with h
  · rfl
  · exact s.L33_y_local_zero j hj k h

theorem L33_E_ind (μ : Tuple I P → ℝ) (hmarg : s.HasMarginals μ) (j : Fin I.n) (t : ℕ) :
    ∑ ω ∈ outcomes P K, μ ω * (if j ∈ atN ω t then (1:ℝ) else 0) = s.yN j t := by
  unfold atN yN
  by_cases ht : t < P.len
  · simp only [dif_pos ht]
    unfold y
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    have hmaps : ∀ ω ∈ (outcomes P K).filter (fun ω => j ∈ ω ⟨t, ht⟩),
        ω ⟨t, ht⟩ ∈ (P.configs K ⟨t, ht⟩).filter (fun C => j ∈ C) := by
      intro ω hω
      rw [Finset.mem_filter] at hω ⊢
      exact ⟨L33_mem_outcomes hω.1 _, hω.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro C hC
    rw [Finset.mem_filter] at hC
    rw [← hmarg ⟨t, ht⟩ C, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext ω; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, h3 ▸ hC.2, h3⟩
  · simp [dif_neg ht]

theorem L33_storeAt_isSome {ω : Tuple I P} (hω : ω ∈ outcomes P K) {t : ℕ} {j : Fin I.n}
    (h : j ∈ atN ω t) : (s.storeAt ω t j).isSome := by
  unfold atN at h; unfold storeAt
  split_ifs at h ⊢ with ht
  · obtain ⟨_, hsch, _⟩ := s.store_ok _ _ (L33_mem_outcomes hω ⟨t, ht⟩)
    have : j ∈ scheduled (s.store ⟨t, ht⟩ (ω ⟨t, ht⟩)) := by rw [hsch]; exact h
    simpa [scheduled] using this
  · simp at h

theorem L33_storeAt_some {ω : Tuple I P} {t : ℕ} {j : Fin I.n} {e : Fin I.m × ℝ}
    (h : s.storeAt ω t j = some e) : ∃ B : Fin P.len, s.store B (ω B) j = some e := by
  unfold storeAt at h
  split_ifs at h with ht
  exact ⟨_, h⟩

theorem L33_keep_some (side : Fin I.n → Bool) (J : Finset (Fin I.n)) {ω : Tuple I P}
    {j : Fin I.n} {e : Fin I.m × ℝ} (h : s.keepSched side J ω j = some e) :
    ∃ B : Fin P.len, s.store B (ω B) j = some e := by
  unfold keepSched at h
  dsimp only at h
  split_ifs at h <;> exact s.L33_storeAt_some h

theorem L33_hi_le_lo {B₁ B₂ : Fin P.len} (h : B₁ < B₂) : P.hi B₁ ≤ P.lo B₂ := by
  unfold Partition.hi Partition.lo
  apply P.pt_mono.monotone
  have := Fin.lt_def.mp h
  rw [Fin.le_iff_val_le_val]; simp; omega

theorem L33_feasible (side : Fin I.n → Bool) (J : Finset (Fin I.n)) (ω : Tuple I P)
    (hω : ω ∈ outcomes P K) : Feasible I (s.keepSched side J ω) := by
  constructor
  · intro j i S h
    obtain ⟨B, hB⟩ := s.L33_keep_some side J h
    exact (s.store_ok B (ω B) (L33_mem_outcomes hω B)).1.1 j i S hB
  · intro j k i S S' hjk hj hk
    obtain ⟨B₁, h₁⟩ := s.L33_keep_some side J hj
    obtain ⟨B₂, h₂⟩ := s.L33_keep_some side J hk
    have w₁ := s.store_ok B₁ (ω B₁) (L33_mem_outcomes hω B₁)
    have w₂ := s.store_ok B₂ (ω B₂) (L33_mem_outcomes hω B₂)
    by_cases hB : B₁ = B₂
    · subst hB; exact w₁.1.2 j k i S S' hjk h₁ h₂
    · have e₁ := w₁.2.2 j i S h₁
      have e₂ := w₂.2.2 k i S' h₂
      unfold Partition.ExecIn at e₁ e₂
      rcases lt_or_gt_of_ne hB with hlt | hlt
      · left
        have h0 := L33_hi_le_lo hlt
        have : (P.hi B₁ : ℝ) ≤ P.lo B₂ := by exact_mod_cast h0
        linarith [e₁.2, e₂.1]
      · right
        have h0 := L33_hi_le_lo hlt
        have : (P.hi B₂ : ℝ) ≤ P.lo B₁ := by exact_mod_cast h0
        linarith [e₁.1, e₂.2]

theorem L33_E_keep (side : Fin I.n → Bool) (J : Finset (Fin I.n)) (μ : Tuple I P → ℝ)
    (hmarg : s.HasMarginals μ) (hsep : Separates P μ J) (j : Fin I.n) :
    ∑ ω ∈ outcomes P K, μ ω * (if (s.keepSched side J ω j).isSome then (1:ℝ) else 0) =
      if P.IsLocal j then s.yN j (P.BL j)
      else if j ∈ J then s.a j + s.b j
      else s.yN j (if side j then P.BL j else P.BR j) := by
  by_cases hl : P.IsLocal j
  · rw [if_pos hl, ← s.L33_E_ind μ hmarg j (P.BL j)]
    apply Finset.sum_congr rfl; intro ω hω; congr 1
    unfold keepSched; rw [if_pos hl]
    by_cases hA : j ∈ atN ω (P.BL j)
    · have hs' := s.L33_storeAt_isSome hω hA
      simp [hA, hs']
    · simp [hA]
  rw [if_neg hl]
  by_cases hJ : j ∈ J
  · rw [if_pos hJ]
    unfold a b
    rw [← s.L33_E_ind μ hmarg j (P.BL j), ← s.L33_E_ind μ hmarg j (P.BR j),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ω hω
    by_cases hμ0 : μ ω = 0
    · simp [hμ0]
    rw [← mul_add]; congr 1
    unfold keepSched; rw [if_neg hl, if_pos hJ]
    have hs := hsep ω hμ0 j hJ
    by_cases hA : j ∈ atN ω (P.BL j)
    · have hB : j ∉ atN ω (P.BR j) := fun hB => hs ⟨hA, hB⟩
      have hs' := s.L33_storeAt_isSome hω hA
      simp [hA, hB, hs']
    · by_cases hB : j ∈ atN ω (P.BR j)
      · have hs' := s.L33_storeAt_isSome hω hB
        simp [hA, hB, hs']
      · simp [hA, hB]
  · rw [if_neg hJ, ← s.L33_E_ind μ hmarg j _]
    apply Finset.sum_congr rfl; intro ω hω; congr 1
    unfold keepSched; rw [if_neg hl, if_neg hJ]
    dsimp only
    by_cases hA : j ∈ atN ω (if side j = true then P.BL j else P.BR j)
    · have hs' := s.L33_storeAt_isSome hω hA
      simp only [hA, hs', if_true]
    · simp only [hA, if_false, Option.isSome_none]; rfl

theorem L33_E_Akeep (side : Fin I.n → Bool) (J : Finset (Fin I.n)) (μ : Tuple I P → ℝ)
    (hmarg : s.HasMarginals μ) (hsep : Separates P μ J) :
    ∑ ω ∈ outcomes P K, μ ω * (s.Akeep side J ω : ℝ) =
      ∑ j, (if P.IsLocal j then s.yN j (P.BL j)
        else if j ∈ J then s.a j + s.b j
        else s.yN j (if side j then P.BL j else P.BR j)) := by
  have hA : ∀ ω, (s.Akeep side J ω : ℝ) =
      ∑ j, (if (s.keepSched side J ω j).isSome then (1:ℝ) else 0) := by
    intro ω; unfold Akeep scheduled; rw [Finset.card_filter]; push_cast; rfl
  simp_rw [hA, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  exact s.L33_E_keep side J μ hmarg hsep j

theorem L33_job_bound (X : Finset (Fin I.n × Fin I.n)) (Jm : Finset (Fin I.n))
    (side : Fin I.n → Bool) (hside : s.SideRule side) (j : Fin I.n) :
    s.yj j - (if P.IsGlobal j then s.z j else 0) -
      (if P.IsLocal j then s.yN j (P.BL j) else if j ∈ s.coordSet X Jm then s.a j + s.b j
        else s.yN j (if side j then P.BL j else P.BR j))
    ≤ (if s.IsBad j then 4 * s.e j else 0) + (if Matched X j then (1:ℝ)/2 else 0) +
        (if j ∈ Jm then (1:ℝ)/2 else 0) := by
  have hc1 : 0 ≤ (if s.IsBad j then 4 * s.e j else 0) := by
    split_ifs with h
    · have := s.L33_e_nonneg j h.1; linarith
    · exact le_refl 0
  have hc2 : 0 ≤ (if Matched X j then (1:ℝ)/2 else 0) := by split_ifs <;> norm_num
  have hc3 : 0 ≤ (if j ∈ Jm then (1:ℝ)/2 else 0) := by split_ifs <;> norm_num
  by_cases hl : P.IsLocal j
  · have hng : ¬ P.IsGlobal j := fun h => h hl
    rw [if_neg hng, if_pos hl, s.L33_yj_local j hl]
    linarith
  · have hg : P.IsGlobal j := hl
    rw [if_pos hg, if_neg hl, s.L33_yj_global j hg]
    obtain ⟨ha, hb, hab⟩ := s.L33_ab j hg
    by_cases hJ : j ∈ s.coordSet X Jm
    · rw [if_pos hJ]; linarith
    · rw [if_neg hJ]
      have hJ' : ¬ (s.IsGood j ∧ ¬ Matched X j ∧ j ∉ Jm) := by
        intro h; apply hJ; unfold coordSet; simp [h]
      -- the loss equals the smaller boundary marginal
      have hloss : s.a j + s.b j + s.z j - s.z j - s.yN j (if side j then P.BL j else P.BR j)
          ≤ s.a j ∧ s.a j + s.b j + s.z j - s.z j - s.yN j (if side j then P.BL j else P.BR j)
          ≤ s.b j ∧ (¬ (1/4 ≤ s.a j ∧ 1/4 ≤ s.b j) →
            s.a j + s.b j + s.z j - s.z j - s.yN j (if side j then P.BL j else P.BR j)
              ≤ 4 * s.e j) := by
        have hs := hside j hg
        unfold e
        cases hsd : side j
        · have h1 := hs.2 hsd
          simp only [Bool.false_eq_true, if_false]
          rw [show s.yN j (P.BR j) = s.b j from rfl]
          refine ⟨by linarith, by linarith, fun hbad => ?_⟩
          have : s.a j < 1/4 := by
            by_contra hc; push Not at hc; exact hbad ⟨hc, by linarith⟩
          nlinarith [mul_nonneg hb (show (0:ℝ) ≤ 1 - 4 * s.a j by linarith)]
        · have h1 := hs.1 hsd
          simp only [if_true]
          rw [show s.yN j (P.BL j) = s.a j from rfl]
          refine ⟨by linarith, by linarith, fun hbad => ?_⟩
          have : s.b j < 1/4 := by
            by_contra hc; push Not at hc; exact hbad ⟨by linarith, hc⟩
          nlinarith [mul_nonneg ha (show (0:ℝ) ≤ 1 - 4 * s.b j by linarith)]
      obtain ⟨l1, l2, l3⟩ := hloss
      by_cases hgood : s.IsGood j
      · have hmj : Matched X j ∨ j ∈ Jm := by
          by_contra hc; push Not at hc; exact hJ' ⟨hgood, hc.1, hc.2⟩
        have hbad : ¬ s.IsBad j := fun h => h.2 ⟨hgood.2.1, hgood.2.2⟩
        rcases hmj with hm | hm
        · rw [if_pos hm]; linarith
        · rw [if_pos hm]; linarith
      · have hbad : s.IsBad j := ⟨hg, fun h => hgood ⟨hg, h.1, h.2⟩⟩
        rw [if_pos hbad]
        have := l3 hbad.2
        linarith

theorem L33_matched_card (X : Finset (Fin I.n × Fin I.n)) :
    ((Finset.univ.filter (Matched X)).card : ℝ) ≤ 2 * X.card := by
  have hsub : Finset.univ.filter (Matched X) ⊆ X.image Prod.fst ∪ X.image Prod.snd := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨e, he, h⟩ := hj.2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases h with h | h
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (X.image Prod.fst) (X.image Prod.snd)
  have h3 := Finset.card_image_le (s := X) (f := Prod.fst)
  have h4 := Finset.card_image_le (s := X) (f := Prod.snd)
  have : (Finset.univ.filter (Matched X)).card ≤ 2 * X.card := by omega
  exact_mod_cast this

theorem L33_main_bound (X : Finset (Fin I.n × Fin I.n)) (Jm : Finset (Fin I.n))
    (side : Fin I.n → Bool) (hside : s.SideRule side) :
    s.F - s.Z - 4 * s.Pbad - X.card - (Jm.card : ℝ) / 2 ≤
      ∑ j, (if P.IsLocal j then s.yN j (P.BL j)
        else if j ∈ s.coordSet X Jm then s.a j + s.b j
        else s.yN j (if side j then P.BL j else P.BR j)) := by
  have hb := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => s.L33_job_bound X Jm side hside j)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib] at hb
  have hF : s.F = ∑ j, s.yj j := rfl
  have hZ : s.Z = ∑ j, (if P.IsGlobal j then s.z j else 0) := by
    unfold Z; rw [Finset.sum_filter]
  have hP : ∑ j, (if s.IsBad j then 4 * s.e j else 0) = 4 * s.Pbad := by
    unfold Pbad; rw [Finset.mul_sum, Finset.sum_filter]
  have hM : ∑ j, (if Matched X j then (1:ℝ)/2 else 0) =
      ((Finset.univ.filter (Matched X)).card : ℝ) / 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hJ : ∑ j, (if j ∈ Jm then (1:ℝ)/2 else 0) = (Jm.card : ℝ) / 2 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show Finset.univ.filter (fun j => j ∈ Jm) = Jm by ext; simp]; ring
  have hmc := L33_matched_card (I := I) X
  rw [hP, hM, hJ] at hb
  rw [hF, hZ]
  linarith

theorem L33_iii (X : Finset (Fin I.n × Fin I.n)) (Jm : Finset (Fin I.n)) :
    s.F - 4 * s.Dagg - X.card - (Jm.card : ℝ) / 2 ≤
      s.F - s.Z - 4 * s.Pbad - X.card - (Jm.card : ℝ) / 2 := by
  have hG : s.G = s.Z + ∑ j ∈ Finset.univ.filter P.IsGlobal, (s.a j + s.b j) := by
    unfold G Z; rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j hj
    rw [Finset.mem_filter] at hj
    rw [s.L33_yj_global j hj.2]; ring
  have hE : ∑ j ∈ Finset.univ.filter P.IsGlobal, s.e j =
      (∑ j ∈ Finset.univ.filter P.IsGlobal, (s.a j + s.b j)) / 4 - s.W := by
    unfold e W; rw [Finset.sum_sub_distrib, Finset.sum_div]
  have hPle : s.Pbad ≤ ∑ j ∈ Finset.univ.filter P.IsGlobal, s.e j := by
    unfold Pbad
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.1⟩
    · intro j hj _; rw [Finset.mem_filter] at hj; exact s.L33_e_nonneg j hj.2
  unfold Dagg
  linarith

end ConfigSol
end CoordBoundaries.Throughput

open CoordBoundaries.Throughput in
theorem solution {I : Instance} (hI : I.Valid) {P : Partition I.T} {K : ℕ}
    (s : ConfigSol I P K) (X : Finset (Fin I.n × Fin I.n)) (hX : s.IsMaximalCrossMatching X)
    (Jm : Finset (Fin I.n)) (side : Fin I.n → Bool) (hside : s.SideRule side)
    (μ : Tuple I P → ℝ) (hμ : IsLaw P K μ) (hmarg : s.HasMarginals μ)
    (hsep : Separates P μ (s.coordSet X Jm)) :
    (∀ ω ∈ outcomes P K, Feasible I (s.keepSched side (s.coordSet X Jm) ω)) ∧
    s.F - s.Z - 4 * s.Pbad - X.card - (Jm.card : ℝ) / 2 ≤
      ∑ ω ∈ outcomes P K, μ ω * (s.Akeep side (s.coordSet X Jm) ω : ℝ) ∧
    s.F - 4 * s.Dagg - X.card - (Jm.card : ℝ) / 2 ≤
      s.F - s.Z - 4 * s.Pbad - X.card - (Jm.card : ℝ) / 2 := by
  refine ⟨fun ω hω => s.L33_feasible side _ ω hω, ?_, s.L33_iii X Jm⟩
  rw [s.L33_E_Akeep side _ μ hmarg hsep]
  exact s.L33_main_bound X Jm side hside
