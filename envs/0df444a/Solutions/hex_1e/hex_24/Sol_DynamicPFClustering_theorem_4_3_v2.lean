-- Prove2me | solution 1 for DynamicPFClustering.theorem_4_3_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:30:27.626487+00:00
-- url     : https://prove2.me/submissions/52b044cd-6afa-4bd2-8824-2eb4234d1a25

import Definitions.hex_8c.hex_ac.Def_DynamicPFClustering_Replacement

set_option autoImplicit false

open Classical


-- ===== Solutions/R/QGC.lean =====



namespace DynamicPFClustering

namespace RP

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

theorem rb_mono (P : Problem Agent X) {S T : Group Agent} (hST : S ⊆ T) (hS : S.Nonempty) :
    P.ballRadius S ≤ P.ballRadius T :=
  P.ball_minimal S (P.ballCenter T) (P.ballRadius T) hS (P.ballCenter_feasible T)
    (fun i hi => P.ball_contains T i (hST hi))

theorem dist_le_two_rb (P : Problem Agent X) {S : Group Agent} {i j : Agent} (hi : i ∈ S)
    (hj : j ∈ S) : dist (P.location i) (P.location j) ≤ 2 * P.ballRadius S := by
  have h1 := P.ball_contains S i hi
  have h2 := P.ball_contains S j hj
  have := dist_triangle_right (P.location i) (P.location j) (P.ballCenter S)
  linarith

theorem localRadius_le (P : Problem Agent X) {N S : Population Agent} {h : ℕ} {i : Agent}
    (hSN : S ⊆ N) (hi : i ∈ S) (hS : h ≤ S.card) :
    P.localRadius N h i ≤ P.ballRadius S :=
  P.localBall_minimal N h i S (hSN hi) (hS.trans (Finset.card_le_card hSN)) hSN hi hS

theorem localRadius_anti (P : Problem Agent X) {N N' : Population Agent} {h : ℕ} {i : Agent}
    (hNN : N ⊆ N') (hi : i ∈ N) (hN : h ≤ N.card) :
    P.localRadius N' h i ≤ P.localRadius N h i :=
  localRadius_le P ((P.localBall_subset N h i).trans hNN) (P.localBall_mem N h i hi hN)
    (P.localBall_card N h i hi hN)

theorem localRadius_nonneg (P : Problem Agent X) (N : Population Agent) (h : ℕ) (i : Agent) :
    0 ≤ P.localRadius N h i := P.ballRadius_nonneg _

theorem mem_covered {groups : GroupFamily Agent} {i : Agent} :
    i ∈ covered groups ↔ ∃ G ∈ groups, i ∈ G := by
  simp [covered]

theorem subset_covered {groups : GroupFamily Agent} {G : Group Agent} (hG : G ∈ groups) :
    G ⊆ covered groups := fun i hi => mem_covered.2 ⟨G, hG, hi⟩

theorem covered_union (A B : GroupFamily Agent) :
    covered (A ∪ B) = covered A ∪ covered B := by
  ext i; simp [mem_covered, or_and_right, exists_or]

/-- Invariant of QualifiedGroupCapture states. -/
structure QInv (P : Problem Agent X) (N input : Population Agent) (h : ℕ)
    (s : QualifiedCaptureState Agent) : Prop where
  working_sub : s.working ⊆ input
  group_sub : ∀ G ∈ s.groups, G ⊆ input
  group_card : ∀ G ∈ s.groups, G.card = h
  group_qual : ∀ G ∈ s.groups, IsQualified P N h G
  disj_working : ∀ G ∈ s.groups, Disjoint G s.working
  pairwise : PairwiseDisjoint s.groups
  trapped : ∀ S : Group Agent, S ⊆ input \ covered s.groups → IsQualified P N h S →
    S ⊆ s.working

theorem QInv.init (P : Problem Agent X) (N input : Population Agent) (h : ℕ) :
    QInv P N input h { working := input, groups := ∅ } where
  working_sub := subset_rfl
  group_sub := by simp
  group_card := by simp
  group_qual := by simp
  disj_working := by simp
  pairwise := by simp [PairwiseDisjoint]
  trapped := fun S hS _ => hS.trans Finset.sdiff_subset

theorem QInv.step {P : Problem Agent X} {N input : Population Agent} {h : ℕ}
    (hsub : input ⊆ N) (hh : 1 ≤ h) {s s' : QualifiedCaptureState Agent}
    (hI : QInv P N input h s) (hstep : QualifiedCaptureStep P N h s s') :
    QInv P N input h s' := by
  obtain ⟨B, ⟨hBw, hBc, hBmin⟩, hcase⟩ := hstep
  dsimp only at hcase
  have hBne : B.Nonempty := by
    rw [← Finset.card_pos, hBc]; omega
  rcases hcase with ⟨_, hw, hg⟩ | ⟨hbad, hw, hg⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hw]; exact Finset.sdiff_subset.trans hI.working_sub
    · rw [hg]; exact hI.group_sub
    · rw [hg]; exact hI.group_card
    · rw [hg]; exact hI.group_qual
    · rw [hg, hw]; intro G hG
      exact (hI.disj_working G hG).mono_right Finset.sdiff_subset
    · rw [hg]; exact hI.pairwise
    · intro S hS hq
      rw [hg] at hS
      have hSw := hI.trapped S hS hq
      rw [hw]
      intro i hi
      refine Finset.mem_sdiff.2 ⟨hSw hi, ?_⟩
      intro hib
      rw [Finset.mem_filter] at hib
      obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hq.2.1
      have hTne : T.Nonempty := by rw [← Finset.card_pos, hTc]; omega
      have h1 := hBmin T (hTS.trans hSw) hTc
      have h2 := rb_mono P hTS hTne
      have h3 := hq.2.2 i hi
      have h4 := hib.2
      linarith
  · have hBsub : B ⊆ input := hBw.trans hI.working_sub
    have hBq : IsQualified P N h B := by
      refine ⟨hBsub.trans hsub, hBc.ge, ?_⟩
      intro i hi
      by_contra hc
      push Not at hc
      have : i ∈ B.filter fun i => 2 * P.localRadius N h i < P.ballRadius B :=
        Finset.mem_filter.2 ⟨hi, hc⟩
      rw [hbad] at this
      simp at this
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hw]; exact Finset.sdiff_subset.trans hI.working_sub
    · rw [hg]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact hBsub
      · exact hI.group_sub G hG
    · rw [hg]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact hBc
      · exact hI.group_card G hG
    · rw [hg]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact hBq
      · exact hI.group_qual G hG
    · rw [hg, hw]; intro G hG
      rcases Finset.mem_insert.1 hG with rfl | hG
      · exact Finset.disjoint_sdiff
      · exact (hI.disj_working G hG).mono_right Finset.sdiff_subset
    · rw [hg]; intro G hG H hH hGH
      rcases Finset.mem_insert.1 hG with hG1 | hG1 <;>
        rcases Finset.mem_insert.1 hH with hH1 | hH1
      · exact absurd (hG1.trans hH1.symm) hGH
      · subst hG1; exact ((hI.disj_working H hH1).mono_right hBw).symm
      · subst hH1; exact (hI.disj_working G hG1).mono_right hBw
      · exact hI.pairwise G hG1 H hH1 hGH
    · intro S hS hq
      rw [hg] at hS
      have hS' : S ⊆ input \ covered s.groups := by
        intro i hi
        have := hS hi
        rw [Finset.mem_sdiff, mem_covered] at this ⊢
        refine ⟨this.1, fun ⟨G, hG, hiG⟩ => this.2 ⟨G, Finset.mem_insert_of_mem hG, hiG⟩⟩
      have hSw := hI.trapped S hS' hq
      rw [hw]
      intro i hi
      refine Finset.mem_sdiff.2 ⟨hSw hi, fun hiB => ?_⟩
      have := hS hi
      rw [Finset.mem_sdiff, mem_covered] at this
      exact this.2 ⟨B, Finset.mem_insert_self _ _, hiB⟩

/-- Full specification of QualifiedGroupCapture (contains Lemma 4.2). -/
theorem qgc_spec {P : Problem Agent X} {N input : Population Agent} {h : ℕ}
    {groups : GroupFamily Agent} (hsub : input ⊆ N)
    (hq : QualifiedGroupCapture P N input h groups) :
    1 ≤ h ∧ PairwiseDisjoint groups ∧
      (∀ G ∈ groups, G ⊆ input ∧ G.card = h ∧ IsQualified P N h G) ∧
      ¬ ∃ S : Group Agent, S ⊆ input \ covered groups ∧ IsQualified P N h S := by
  obtain ⟨final, hrt, hcard, rfl⟩ := hq
  have hh : 1 ≤ h := by omega
  have hI : QInv P N input h final := by
    clear hcard
    induction hrt with
    | refl => exact QInv.init P N input h
    | tail _ hst ih => exact ih.step hsub hh hst
  refine ⟨hh, hI.pairwise, fun G hG => ⟨hI.group_sub G hG, hI.group_card G hG,
    hI.group_qual G hG⟩, ?_⟩
  rintro ⟨S, hS, hq⟩
  have := Finset.card_le_card (hI.trapped S hS hq)
  have := hq.2.1
  omega

/-- QualifiedGroupCapture always terminates when `1 ≤ h`. -/
theorem qgc_exists (P : Problem Agent X) (N input : Population Agent) (h : ℕ) (hh : 1 ≤ h) :
    ∃ groups, QualifiedGroupCapture P N input h groups := by
  suffices H : ∀ n, ∀ s : QualifiedCaptureState Agent, s.working.card = n →
      ∃ final, Relation.ReflTransGen (QualifiedCaptureStep P N h) s final ∧
        final.working.card < h by
    obtain ⟨final, h1, h2⟩ := H _ { working := input, groups := ∅ } rfl
    exact ⟨final.groups, final, h1, h2, rfl⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs
  by_cases hlt : s.working.card < h
  · exact ⟨s, Relation.ReflTransGen.refl, hlt⟩
  push Not at hlt
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image (s.working.powersetCard h)
    P.ballRadius (Finset.powersetCard_nonempty.2 hlt)
  rw [Finset.mem_powersetCard] at hBmem
  have hBmin' : IsMinimumHGroup P s.working h B := by
    refine ⟨hBmem.1, hBmem.2, fun S hS hSc => hBmin S ?_⟩
    rw [Finset.mem_powersetCard]; exact ⟨hS, hSc⟩
  have hBne : B.Nonempty := by rw [← Finset.card_pos, hBmem.2]; omega
  set bad := B.filter fun i => 2 * P.localRadius N h i < P.ballRadius B with hbad_def
  by_cases hb : bad.Nonempty
  · let s' : QualifiedCaptureState Agent := { working := s.working \ bad, groups := s.groups }
    have hlt' : s'.working.card < n := by
      rw [← hs]
      apply Finset.card_lt_card
      refine Finset.sdiff_ssubset ((Finset.filter_subset _ _).trans hBmem.1) hb
    obtain ⟨final, h1, h2⟩ := ih _ hlt' s' rfl
    refine ⟨final, Relation.ReflTransGen.head ?_ h1, h2⟩
    exact ⟨B, hBmin', Or.inl ⟨hb, rfl, rfl⟩⟩
  · have hb' : bad = ∅ := Finset.not_nonempty_iff_eq_empty.1 hb
    let s' : QualifiedCaptureState Agent :=
      { working := s.working \ B, groups := insert B s.groups }
    have hlt' : s'.working.card < n := by
      rw [← hs]
      apply Finset.card_lt_card
      exact Finset.sdiff_ssubset hBmem.1 hBne
    obtain ⟨final, h1, h2⟩ := ih _ hlt' s' rfl
    refine ⟨final, Relation.ReflTransGen.head ?_ h1, h2⟩
    exact ⟨B, hBmin', Or.inr ⟨hb', rfl, rfl⟩⟩

end RP

end DynamicPFClustering


-- ===== Solutions/R/PF.lean =====



namespace DynamicPFClustering

namespace RP

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- The chain argument of Lemma 4.9, Case 3: from any agent, a chain of local balls with
halving radii reaches an assigned agent. -/
theorem chain (P : Problem Agent X) (N : Population Agent) (h : ℕ)
    (groups : GroupFamily Agent) (hN : h ≤ N.card)
    (hmax : ¬ ∃ S : Group Agent, S ⊆ N \ covered groups ∧ IsQualified P N h S) :
    ∀ j ∈ N, ∃ G ∈ groups, ∃ i ∈ G,
      dist (P.location j) (P.location i) ≤ 4 * P.localRadius N h j ∧
      P.localRadius N h i ≤ P.localRadius N h j := by
  suffices H : ∀ m, ∀ j ∈ N,
      (N.filter fun j' => P.localRadius N h j' < P.localRadius N h j).card = m →
      ∃ G ∈ groups, ∃ i ∈ G,
        dist (P.location j) (P.location i) ≤ 4 * P.localRadius N h j ∧
        P.localRadius N h i ≤ P.localRadius N h j from
    fun j hj => H _ j hj rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro j hj hm
  set B := P.localBall N h j with hB
  have hBN : B ⊆ N := P.localBall_subset N h j
  have hjB : j ∈ B := P.localBall_mem N h j hj hN
  have hBc : h ≤ B.card := P.localBall_card N h j hj hN
  have hRj : P.localRadius N h j = P.ballRadius B := rfl
  have hR0 := localRadius_nonneg P N h j
  by_cases hcov : ∃ i ∈ B, i ∈ covered groups
  · obtain ⟨i, hiB, hic⟩ := hcov
    obtain ⟨G, hG, hiG⟩ := mem_covered.1 hic
    refine ⟨G, hG, i, hiG, ?_, ?_⟩
    · have := dist_le_two_rb P hjB hiB
      rw [hRj]; rw [hRj] at hR0; linarith
    · rw [hRj]; exact localRadius_le P hBN hiB hBc
  · push Not at hcov
    have hBU : B ⊆ N \ covered groups := fun i hi => Finset.mem_sdiff.2 ⟨hBN hi, hcov i hi⟩
    have hnq : ¬ IsQualified P N h B := fun hq => hmax ⟨B, hBU, hq⟩
    simp only [IsQualified, not_and, not_forall, not_le] at hnq
    obtain ⟨j1, hj1B, hj1⟩ := hnq hBN hBc
    have hj1N : j1 ∈ N := hBN hj1B
    have hlt : P.localRadius N h j1 < P.localRadius N h j := by
      have := localRadius_nonneg P N h j1
      rw [hRj]; linarith
    have hm' : (N.filter fun j' => P.localRadius N h j' < P.localRadius N h j1).card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨j1, Finset.mem_filter.2 ⟨hj1N, hlt⟩, fun h' => ?_⟩
        exact lt_irrefl _ (Finset.mem_filter.1 h').2
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans hlt⟩
    obtain ⟨G, hG, i, hiG, hd, hR⟩ := ih _ hm' j1 hj1N rfl
    refine ⟨G, hG, i, hiG, ?_, hR.trans hlt.le⟩
    have h1 := dist_le_two_rb P hjB hj1B
    have h2 := dist_triangle (P.location j) (P.location j1) (P.location i)
    rw [hRj] at hlt ⊢
    linarith

/-- Lemma 4.9 (general form). -/
theorem pf_of_maximal (P : Problem Agent X) (N : Population Agent) (C : CenterSet X) (h : ℕ)
    (groups : GroupFamily Agent) (alpha : ℝ) (halpha : 1 ≤ alpha)
    (hmax : IsMaximalQualifiedFamily P N h groups)
    (hserve : ∀ G ∈ groups, ∃ c ∈ C, dist (P.ballCenter G) c ≤ alpha * P.ballRadius G) :
    P.SatisfiesPF N C 1 (2 * alpha + 4) h := by
  obtain ⟨_, hqual, hno⟩ := hmax
  refine ⟨le_rfl, by linarith, ?_⟩
  intro S hSN hSc y hy
  have hSc' : h ≤ S.card := by exact_mod_cast (by simpa using hSc : (h : ℝ) ≤ S.card)
  have hh : 1 ≤ h := by
    by_contra h0
    have h0 : h = 0 := by omega
    apply hno
    refine ⟨∅, Finset.empty_subset _, Finset.empty_subset _, by simp [h0], by simp⟩
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  have hNc : h ≤ N.card := hSc'.trans (Finset.card_le_card hSN)
  obtain ⟨i', hi'S, hi'max⟩ := Finset.exists_max_image S (fun i => dist (P.location i) y) hSne
  set r := dist (P.location i') y with hr
  have hrbS : P.ballRadius S ≤ r := P.ball_minimal S y r hSne hy hi'max
  have hr0 : 0 ≤ r := dist_nonneg
  suffices hc : ∃ c ∈ C, dist y c ≤ (2 * alpha + 3) * r by
    obtain ⟨c, hc, hd⟩ := hc
    refine ⟨i', hi'S, c, hc, ?_⟩
    have := dist_triangle (P.location i') y c
    rw [← hr] at this ⊢
    linarith
  by_cases hcov : ∃ i ∈ S, i ∈ covered groups
  · obtain ⟨i, hiS, hic⟩ := hcov
    obtain ⟨G, hG, hiG⟩ := mem_covered.1 hic
    obtain ⟨c, hcC, hcd⟩ := hserve G hG
    refine ⟨c, hcC, ?_⟩
    have hq := (hqual G hG).2.2 i hiG
    have hR := localRadius_le P hSN hiS hSc'
    have hrbG : P.ballRadius G ≤ 2 * r := by linarith
    have hrbG0 := P.ballRadius_nonneg G
    have h1 := dist_triangle4 y (P.location i) (P.ballCenter G) c
    have h2 : dist y (P.location i) ≤ r := by rw [dist_comm]; exact hi'max i hiS
    have h3 := P.ball_contains G i hiG
    have h4 : alpha * P.ballRadius G ≤ alpha * (2 * r) :=
      mul_le_mul_of_nonneg_left hrbG (by linarith)
    nlinarith
  · push Not at hcov
    have hSU : S ⊆ N \ covered groups := fun i hi => Finset.mem_sdiff.2 ⟨hSN hi, hcov i hi⟩
    have hnq : ¬ IsQualified P N h S := fun hq => hno ⟨S, hSU, hq⟩
    simp only [IsQualified, not_and, not_forall, not_le] at hnq
    obtain ⟨i0, hi0S, hi0⟩ := hnq hSN hSc'
    obtain ⟨G, hG, i, hiG, hd, hR⟩ := chain P N h groups hNc hno i0 (hSN hi0S)
    obtain ⟨c, hcC, hcd⟩ := hserve G hG
    refine ⟨c, hcC, ?_⟩
    have hq := (hqual G hG).2.2 i hiG
    have hrbG : P.ballRadius G ≤ r := by linarith
    have hrbG0 := P.ballRadius_nonneg G
    have h1 := dist_triangle4 y (P.location i0) (P.location i) (P.ballCenter G)
    have h1' := dist_triangle y (P.ballCenter G) c
    have h2 : dist y (P.location i0) ≤ r := by rw [dist_comm]; exact hi'max i0 hi0S
    have h3 := P.ball_contains G i hiG
    have h4 : alpha * P.ballRadius G ≤ alpha * r :=
      mul_le_mul_of_nonneg_left hrbG (by linarith)
    have h5 : 0 ≤ (alpha - 1) * r := mul_nonneg (by linarith) hr0
    linarith

end RP

end DynamicPFClustering


-- ===== Solutions/R/Bounds.lean =====



namespace DynamicPFClustering

namespace RP

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

theorem nearest_le (P : Problem Agent X) (a : Agent) (G : Group Agent) :
    dist (P.location a) (P.nearestCenter a) ≤ dist (P.location a) (P.ballCenter G) :=
  P.nearestCenter_minimal a _ (P.ballCenter_feasible G)

/-- Core of Lemma 4.6. -/
theorem ins_bound (P : Problem Agent X) (h : ℕ) (N : Population Agent)
    (groups : GroupFamily Agent) (a : Agent) (ha : a ∉ N)
    (hsub : ∀ G' ∈ groups, G' ⊆ N)
    (hqual : ∀ G' ∈ groups, IsQualified P N h G')
    (hmax : ¬ ∃ S : Group Agent, S ⊆ N \ covered groups ∧ IsQualified P N h S)
    (G : Group Agent)
    (hGU : G ⊆ insert a N \ covered (groups.filter fun G' => IsQualified P (insert a N) h G'))
    (hGq : IsQualified P (insert a N) h G) :
    dist (P.ballCenter G) (P.nearestCenter a) ≤ 8 * P.ballRadius G := by
  have hrb0 := P.ballRadius_nonneg G
  have hGN' : G ⊆ insert a N := hGq.1
  have hhG : h ≤ G.card := hGq.2.1
  by_cases haG : a ∈ G
  · have h1 := P.ball_contains G a haG
    have h2 := nearest_le P a G
    have h3 := dist_triangle (P.ballCenter G) (P.location a) (P.nearestCenter a)
    rw [dist_comm] at h1
    rw [dist_comm (P.location a) (P.ballCenter G)] at h2
    linarith
  have hGN : G ⊆ N := by
    intro i hi
    rcases Finset.mem_insert.1 (hGN' hi) with rfl | h'
    · exact absurd hi haG
    · exact h'
  have hNc : h ≤ N.card := hhG.trans (Finset.card_le_card hGN)
  by_cases hcov : ∃ i ∈ G, i ∈ covered groups
  · obtain ⟨is, hisG, hisc⟩ := hcov
    obtain ⟨G', hG', hisG'⟩ := mem_covered.1 hisc
    have hG'nq : ¬ IsQualified P (insert a N) h G' := by
      intro hq
      have := (Finset.mem_sdiff.1 (hGU hisG)).2
      exact this (mem_covered.2 ⟨G', Finset.mem_filter.2 ⟨hG', hq⟩, hisG'⟩)
    have hG'q := hqual G' hG'
    have hG'N' : G' ⊆ insert a N := (hsub G' hG').trans (Finset.subset_insert _ _)
    simp only [IsQualified, not_and, not_forall, not_le] at hG'nq
    obtain ⟨i, hiG', hi⟩ := hG'nq hG'N' hG'q.2.1
    have hiN : i ∈ N := hsub G' hG' hiG'
    -- r_ball(G') ≤ 2 r_ball(G)
    have hRis := localRadius_le P hGN hisG hhG
    have hG'G : P.ballRadius G' ≤ 2 * P.ballRadius G := by
      have := hG'q.2.2 is hisG'; linarith
    -- the local ball of i in N ∪ {a} contains a
    have hN'c : h ≤ (insert a N).card := hNc.trans (Finset.card_le_card (Finset.subset_insert _ _))
    set B := P.localBall (insert a N) h i with hB
    have hBN' : B ⊆ insert a N := P.localBall_subset _ _ _
    have hiB : i ∈ B := P.localBall_mem _ _ _ (Finset.mem_insert_of_mem hiN) hN'c
    have hBc : h ≤ B.card := P.localBall_card _ _ _ (Finset.mem_insert_of_mem hiN) hN'c
    have hRB : P.localRadius (insert a N) h i = P.ballRadius B := rfl
    have haB : a ∈ B := by
      by_contra haB
      have hBN : B ⊆ N := by
        intro x hx
        rcases Finset.mem_insert.1 (hBN' hx) with rfl | h'
        · exact absurd hx haB
        · exact h'
      have h1 := localRadius_le P hBN hiB hBc
      have h2 := hG'q.2.2 i hiG'
      rw [hRB] at hi
      linarith
    have d1 := dist_le_two_rb P hiB haB
    have d2 := dist_le_two_rb P hisG' hiG'
    have d3 : dist (P.location a) (P.nearestCenter a) ≤ P.ballRadius B := by
      have := P.nearestCenter_minimal a (P.ballCenter B) (P.ballCenter_feasible B)
      have := P.ball_contains B a haB
      linarith
    have d4 := P.ball_contains G is hisG
    rw [dist_comm] at d4
    have t1 := dist_triangle4 (P.ballCenter G) (P.location is) (P.location i) (P.location a)
    have t2 := dist_triangle (P.ballCenter G) (P.location a) (P.nearestCenter a)
    rw [hRB] at hi
    linarith
  · push Not at hcov
    exfalso
    apply hmax
    refine ⟨G, fun i hi => Finset.mem_sdiff.2 ⟨hGN hi, hcov i hi⟩, hGN, hhG, ?_⟩
    intro i hi
    have h1 := hGq.2.2 i hi
    have h2 := localRadius_anti P (Finset.subset_insert a N) (hGN hi) hNc (h := h)
    linarith

/-- Core of Lemma 4.7. -/
theorem del_bound (P : Problem Agent X) (h : ℕ) (N : Population Agent)
    (groups : GroupFamily Agent) (d : Agent) (hd : d ∈ N)
    (hsub : ∀ G' ∈ groups, G' ⊆ N)
    (hcard : ∀ G' ∈ groups, G'.card = h)
    (hqual : ∀ G' ∈ groups, IsQualified P N h G')
    (hmax : ¬ ∃ S : Group Agent, S ⊆ N \ covered groups ∧ IsQualified P N h S)
    (G : Group Agent)
    (hGU : ∀ i ∈ G, ∀ G' ∈ groups, i ∈ G' → d ∈ G')
    (hGq : IsQualified P (N.erase d) h G) :
    dist (P.ballCenter G) (P.nearestCenter d) ≤ 7 * P.ballRadius G := by
  have hrb0 := P.ballRadius_nonneg G
  have hGN'' : G ⊆ N.erase d := hGq.1
  have hGN : G ⊆ N := hGN''.trans (Finset.erase_subset _ _)
  have hhG : h ≤ G.card := hGq.2.1
  by_cases hcov : ∃ i ∈ G, i ∈ covered groups
  · obtain ⟨is, hisG, hisc⟩ := hcov
    obtain ⟨G', hG', hisG'⟩ := mem_covered.1 hisc
    have hdG' := hGU is hisG G' hG' hisG'
    have hG'q := hqual G' hG'
    have hRis := localRadius_le P hGN hisG hhG
    have hG'G : P.ballRadius G' ≤ 2 * P.ballRadius G := by
      have := hG'q.2.2 is hisG'; linarith
    have d1 := dist_le_two_rb P hisG' hdG'
    have d3 : dist (P.location d) (P.nearestCenter d) ≤ P.ballRadius G' := by
      have := P.nearestCenter_minimal d (P.ballCenter G') (P.ballCenter_feasible G')
      have := P.ball_contains G' d hdG'
      linarith
    have d4 := P.ball_contains G is hisG
    rw [dist_comm] at d4
    have t1 := dist_triangle4 (P.ballCenter G) (P.location is) (P.location d)
      (P.nearestCenter d)
    linarith
  · push Not at hcov
    have hGU' : G ⊆ N \ covered groups := fun i hi => Finset.mem_sdiff.2 ⟨hGN hi, hcov i hi⟩
    have hnq : ¬ IsQualified P N h G := fun hq => hmax ⟨G, hGU', hq⟩
    simp only [IsQualified, not_and, not_forall, not_le] at hnq
    obtain ⟨i, hiG, hi⟩ := hnq hGN hhG
    have hiN : i ∈ N := hGN hiG
    have hNc : h ≤ N.card := hhG.trans (Finset.card_le_card hGN)
    set B := P.localBall N h i with hB
    have hBN : B ⊆ N := P.localBall_subset _ _ _
    have hiB : i ∈ B := P.localBall_mem _ _ _ hiN hNc
    have hBc : h ≤ B.card := P.localBall_card _ _ _ hiN hNc
    have hRB : P.localRadius N h i = P.ballRadius B := rfl
    have hdB : d ∈ B := by
      by_contra hdB
      have hBN'' : B ⊆ N.erase d := fun x hx =>
        Finset.mem_erase.2 ⟨fun h' => hdB (h' ▸ hx), hBN hx⟩
      have h1 := localRadius_le P hBN'' hiB hBc
      have h2 := hGq.2.2 i hiG
      rw [hRB] at hi
      linarith
    have d1 := dist_le_two_rb P hiB hdB
    have d4 := P.ball_contains G i hiG
    rw [dist_comm] at d4
    have t1 := dist_triangle (P.ballCenter G) (P.location i) (P.location d)
    have d3 := nearest_le P d G
    rw [dist_comm (P.location d) (P.ballCenter G)] at d3
    have t2 := dist_triangle (P.ballCenter G) (P.location d) (P.nearestCenter d)
    rw [hRB] at hi
    linarith

end RP

end DynamicPFClustering


-- ===== Solutions/R/Inv.lean =====



namespace DynamicPFClustering

namespace RP

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

/-- Group part of the state invariant (Lemma 4.5 plus `|G| = h`). -/
structure GInv (P : Problem Agent X) (h : ℕ) (N : Population Agent)
    (groups : GroupFamily Agent) : Prop where
  sub : ∀ G ∈ groups, G ⊆ N
  card : ∀ G ∈ groups, G.card = h
  qual : ∀ G ∈ groups, IsQualified P N h G
  pairwise : PairwiseDisjoint groups
  maximal : ¬ ∃ S : Group Agent, S ⊆ N \ covered groups ∧ IsQualified P N h S

/-- Full state invariant. -/
structure SInv (P : Problem Agent X) (k h : ℕ) (s : ReplacementState Agent X) : Prop where
  g : GInv P h s.population s.groups
  serve_mem : ∀ G ∈ s.groups, s.serve G ∈ s.centers
  serve_close : ∀ G ∈ s.groups, dist (P.ballCenter G) (s.serve G) ≤ 8 * P.ballRadius G
  feasible : ∀ c ∈ s.centers, c ∈ P.feasible
  card : s.centers.card = k

theorem disj_of_sub_sdiff {U : Population Agent} {A : GroupFamily Agent} {G H : Group Agent}
    (hG : G ⊆ U \ covered A) (hH : H ∈ A) : Disjoint G H := by
  rw [Finset.disjoint_left]
  intro i hiG hiH
  exact (Finset.mem_sdiff.1 (hG hiG)).2 (mem_covered.2 ⟨H, hH, hiH⟩)

theorem not_mem_of_sub_sdiff {U : Population Agent} {A : GroupFamily Agent} {G : Group Agent}
    (hG : G ⊆ U \ covered A) (hne : G.Nonempty) : G ∉ A := by
  intro hA
  obtain ⟨i, hi⟩ := hne
  exact (Finset.mem_sdiff.1 (hG hi)).2 (mem_covered.2 ⟨G, hA, hi⟩)

/-- Combining a family of survivors with the output of QualifiedGroupCapture on the remaining
agents. -/
theorem ginv_union {P : Problem Agent X} {h : ℕ} {N : Population Agent}
    {survivors fresh : GroupFamily Agent}
    (hs_sub : ∀ G ∈ survivors, G ⊆ N) (hs_card : ∀ G ∈ survivors, G.card = h)
    (hs_qual : ∀ G ∈ survivors, IsQualified P N h G) (hs_pw : PairwiseDisjoint survivors)
    (hq : QualifiedGroupCapture P N (N \ covered survivors) h fresh) :
    GInv P h N (survivors ∪ fresh) ∧ 1 ≤ h ∧
      ∀ G ∈ fresh, G ⊆ N \ covered survivors ∧ G.card = h ∧ IsQualified P N h G := by
  obtain ⟨hh, hpw, hf, hmax⟩ := qgc_spec Finset.sdiff_subset hq
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hh, hf⟩
  · intro G hG
    rcases Finset.mem_union.1 hG with hG | hG
    · exact hs_sub G hG
    · exact (hf G hG).1.trans Finset.sdiff_subset
  · intro G hG
    rcases Finset.mem_union.1 hG with hG | hG
    · exact hs_card G hG
    · exact (hf G hG).2.1
  · intro G hG
    rcases Finset.mem_union.1 hG with hG | hG
    · exact hs_qual G hG
    · exact (hf G hG).2.2
  · intro G hG H hH hGH
    rcases Finset.mem_union.1 hG with hG | hG <;> rcases Finset.mem_union.1 hH with hH | hH
    · exact hs_pw G hG H hH hGH
    · exact (disj_of_sub_sdiff (hf H hH).1 hG).symm
    · exact disj_of_sub_sdiff (hf G hG).1 hH
    · exact hpw G hG H hH hGH
  · rintro ⟨S, hS, hSq⟩
    apply hmax
    refine ⟨S, ?_, hSq⟩
    intro i hi
    have := hS hi
    rw [covered_union] at this
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at this ⊢
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩

/-- The number of groups is bounded by pigeonhole. -/
theorem groups_card_mul_le {h : ℕ} {N : Population Agent} {groups : GroupFamily Agent}
    (hsub : ∀ G ∈ groups, G ⊆ N) (hcard : ∀ G ∈ groups, G.card = h)
    (hpw : PairwiseDisjoint groups) : groups.card * h ≤ N.card := by
  have h1 : (covered groups).card = groups.card * h := by
    unfold covered
    rw [Finset.card_biUnion (t := id) (fun G hG H hH hGH => hpw G hG H hH hGH)]
    simp only [id]
    rw [Finset.sum_congr rfl (fun G hG => hcard G hG)]
    simp
  rw [← h1]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨G, hG, hiG⟩ := mem_covered.1 hi
  exact hsub G hG hiG

theorem openAndDrop_spec {old : CenterSet X} {c : X} {req out : CenterSet X} {k : ℕ}
    (hreq : req ⊆ insert c old) (hk : old.card = k) (hod : OpenAndDrop old c req out) :
    req ⊆ out ∧ out ⊆ insert c old ∧ out.card = k ∧ RecourseAtMost 1 old out := by
  rcases hod with ⟨hc, rfl⟩ | ⟨hc, dr, hdr, hdreq, rfl⟩
  · rw [Finset.insert_eq_of_mem hc] at hreq
    exact ⟨hreq, Finset.subset_insert _ _, hk, by simp [RecourseAtMost]⟩
  · refine ⟨?_, Finset.erase_subset _ _, ?_, ?_, ?_⟩
    · intro x hx
      exact Finset.mem_erase.2 ⟨fun h' => hdreq (h' ▸ hx), hreq hx⟩
    · rw [Finset.card_erase_of_mem hdr, Finset.card_insert_of_notMem hc, hk]; simp
    · calc (old \ (insert c old).erase dr).card ≤ ({dr} : Finset X).card := by
            apply Finset.card_le_card
            intro x hx
            rw [Finset.mem_sdiff, Finset.mem_erase, not_and_or, not_not] at hx
            rcases hx.2 with h' | h'
            · simp [h']
            · exact absurd (Finset.mem_insert_of_mem hx.1) h'
        _ = 1 := by simp
    · calc ((insert c old).erase dr \ old).card ≤ ({c} : Finset X).card := by
            apply Finset.card_le_card
            intro x hx
            rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert] at hx
            rcases hx.1.2 with h' | h'
            · simp [h']
            · exact absurd h' hx.2
        _ = 1 := by simp

/-- Center bookkeeping common to both phases. -/
theorem centers_update {P : Problem Agent X} {k : ℕ} {before after : ReplacementState Agent X}
    {survivors fresh : GroupFamily Agent} {m : X}
    (hfeas : ∀ c ∈ before.centers, c ∈ P.feasible) (hcard : before.centers.card = k)
    (hgroups : after.groups = survivors ∪ fresh)
    (hsurv : ∀ G ∈ survivors, after.serve G ∈ before.centers ∧
      dist (P.ballCenter G) (after.serve G) ≤ 8 * P.ballRadius G)
    (hfresh : ∀ G ∈ fresh, after.serve G = m ∧
      dist (P.ballCenter G) m ≤ 8 * P.ballRadius G)
    (hm : m ∈ P.feasible)
    (hcent : (fresh = ∅ ∧ after.centers = before.centers) ∨
      (fresh.Nonempty ∧ OpenAndDrop before.centers m
        (servingCenters after.serve after.groups) after.centers)) :
    (∀ G ∈ after.groups, after.serve G ∈ after.centers) ∧
    (∀ G ∈ after.groups, dist (P.ballCenter G) (after.serve G) ≤ 8 * P.ballRadius G) ∧
    (∀ c ∈ after.centers, c ∈ P.feasible) ∧ after.centers.card = k ∧
    RecourseAtMost 1 before.centers after.centers := by
  have hclose : ∀ G ∈ after.groups, dist (P.ballCenter G) (after.serve G) ≤
      8 * P.ballRadius G := by
    intro G hG
    rw [hgroups] at hG
    rcases Finset.mem_union.1 hG with hG | hG
    · exact (hsurv G hG).2
    · rw [(hfresh G hG).1]; exact (hfresh G hG).2
  rcases hcent with ⟨hf, hc⟩ | ⟨_, hod⟩
  · refine ⟨?_, hclose, ?_, ?_, ?_⟩
    · intro G hG
      rw [hgroups, hf, Finset.union_empty] at hG
      rw [hc]; exact (hsurv G hG).1
    · rw [hc]; exact hfeas
    · rw [hc]; exact hcard
    · rw [hc]; simp [RecourseAtMost]
  · have hreq : servingCenters after.serve after.groups ⊆ insert m before.centers := by
      intro x hx
      unfold servingCenters at hx
      obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hx
      rw [hgroups] at hG
      rcases Finset.mem_union.1 hG with hG | hG
      · exact Finset.mem_insert_of_mem (hsurv G hG).1
      · rw [(hfresh G hG).1]; exact Finset.mem_insert_self _ _
    obtain ⟨h1, h2, h3, h4⟩ := openAndDrop_spec hreq hcard hod
    refine ⟨?_, hclose, ?_, h3, h4⟩
    · intro G hG
      exact h1 (Finset.mem_image_of_mem _ hG)
    · intro c hc
      rcases Finset.mem_insert.1 (h2 hc) with rfl | hc'
      · exact hm
      · exact hfeas c hc'

theorem recourse_two {A B C : CenterSet X} (h1 : RecourseAtMost 1 A B)
    (h2 : RecourseAtMost 1 B C) : RecourseAtMost 2 A C := by
  constructor
  · calc (A \ C).card ≤ (A \ B ∪ B \ C).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_sdiff] at hx
          by_cases hxB : x ∈ B
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hxB, hx.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx.1, hxB⟩)
      _ ≤ (A \ B).card + (B \ C).card := Finset.card_union_le _ _
      _ ≤ 2 := by have := h1.1; have := h2.1; omega
  · calc (C \ A).card ≤ (C \ B ∪ B \ A).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_sdiff] at hx
          by_cases hxB : x ∈ B
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hxB, hx.2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hx.1, hxB⟩)
      _ ≤ (C \ B).card + (B \ A).card := Finset.card_union_le _ _
      _ ≤ 2 := by have := h1.2; have := h2.2; omega

/-! ### Phase 1 -/

theorem ins_ginv {P : Problem Agent X} {h : ℕ} {N : Population Agent}
    {groups fresh : GroupFamily Agent} {a : Agent} (hI : GInv P h N groups)
    (hq : QualifiedGroupCapture P (insert a N)
      (insert a N \ covered (groups.filter fun G => IsQualified P (insert a N) h G)) h fresh) :
    GInv P h (insert a N) ((groups.filter fun G => IsQualified P (insert a N) h G) ∪ fresh) ∧
      1 ≤ h ∧
      ∀ G ∈ fresh, G ⊆ insert a N \ covered
        (groups.filter fun G => IsQualified P (insert a N) h G) ∧ G.card = h ∧
        IsQualified P (insert a N) h G := by
  apply ginv_union _ _ _ _ hq
  · intro G hG
    exact (hI.sub G (Finset.mem_filter.1 hG).1).trans (Finset.subset_insert _ _)
  · intro G hG; exact hI.card G (Finset.mem_filter.1 hG).1
  · intro G hG; exact (Finset.mem_filter.1 hG).2
  · intro G hG H hH hGH
    exact hI.pairwise G (Finset.mem_filter.1 hG).1 H (Finset.mem_filter.1 hH).1 hGH

theorem insertion_inv {P : Problem Agent X} {k h : ℕ} {a : Agent}
    {before after : ReplacementState Agent X} (hI : SInv P k h before)
    (hph : ReplacementInsertionPhase P k h a before after) :
    SInv P k h after ∧ RecourseAtMost 1 before.centers after.centers ∧
      ∀ G ∈ after.groups \ before.groups,
        dist (P.ballCenter G) (P.nearestCenter a) ≤ 8 * P.ballRadius G := by
  obtain ⟨⟨ha, hpop⟩, hrest⟩ := hph
  dsimp only at hrest
  obtain ⟨fresh, hq, hgroups, hserv_s, hserv_f, hcent⟩ := hrest
  rw [hpop] at hq hgroups hserv_s
  obtain ⟨hG, hh, hf⟩ := ins_ginv hI.g hq
  have hbound : ∀ G ∈ fresh, dist (P.ballCenter G) (P.nearestCenter a) ≤
      8 * P.ballRadius G := fun G hGf =>
    ins_bound P h before.population before.groups a ha hI.g.sub hI.g.qual hI.g.maximal G
      (hf G hGf).1 (hf G hGf).2.2
  obtain ⟨c1, c2, c3, c4, c5⟩ := centers_update (k := k) (m := P.nearestCenter a)
    hI.feasible hI.card hgroups
    (fun G hGs => by
      rw [hserv_s G hGs]
      exact ⟨hI.serve_mem G (Finset.mem_filter.1 hGs).1,
        hI.serve_close G (Finset.mem_filter.1 hGs).1⟩)
    (fun G hGf => ⟨hserv_f G hGf, hbound G hGf⟩)
    (P.nearestCenter_feasible a) hcent
  refine ⟨⟨by rw [hpop, hgroups]; exact hG, c1, c2, c3, c4⟩, c5, ?_⟩
  intro G hG
  rw [Finset.mem_sdiff, hgroups, Finset.mem_union] at hG
  rcases hG.1 with hGs | hGf
  · exact absurd (Finset.mem_filter.1 hGs).1 hG.2
  · exact hbound G hGf

/-! ### Phase 2 -/

theorem survivors_erase {h : ℕ} {groups : GroupFamily Agent} {d : Agent} (hh : 1 ≤ h)
    (hcard : ∀ G ∈ groups, G.card = h) :
    ∀ G ∈ groups.filter (fun G => h ≤ (G.erase d).card), d ∉ G ∧ G.erase d = G := by
  intro G hG
  rw [Finset.mem_filter] at hG
  have hdG : d ∉ G := by
    intro hd
    have := Finset.card_erase_of_mem hd
    rw [hcard G hG.1] at this
    omega
  exact ⟨hdG, Finset.erase_eq_of_notMem hdG⟩

theorem survivors_image {h : ℕ} {groups : GroupFamily Agent} {d : Agent} (hh : 1 ≤ h)
    (hcard : ∀ G ∈ groups, G.card = h) :
    (groups.filter (fun G => h ≤ (G.erase d).card)).image (fun G => G.erase d) =
      groups.filter (fun G => h ≤ (G.erase d).card) := by
  rw [Finset.image_congr (g := id) (fun G hG => (survivors_erase hh hcard G hG).2)]
  simp

theorem del_ginv {P : Problem Agent X} {h : ℕ} {N : Population Agent}
    {groups fresh : GroupFamily Agent} {d : Agent} (hI : GInv P h N groups) (hh : 1 ≤ h)
    (hq : QualifiedGroupCapture P (N.erase d)
      (N.erase d \ covered (groups.filter fun G => h ≤ (G.erase d).card)) h fresh) :
    GInv P h (N.erase d) ((groups.filter fun G => h ≤ (G.erase d).card) ∪ fresh) ∧
      ∀ G ∈ fresh, G ⊆ N.erase d \ covered
        (groups.filter fun G => h ≤ (G.erase d).card) ∧ G.card = h ∧
        IsQualified P (N.erase d) h G := by
  have hsub : ∀ G ∈ groups.filter (fun G => h ≤ (G.erase d).card), G ⊆ N.erase d := by
    intro G hG
    have := survivors_erase hh hI.card G hG
    intro x hx
    exact Finset.mem_erase.2 ⟨fun h' => this.1 (h' ▸ hx),
      hI.sub G (Finset.mem_filter.1 hG).1 hx⟩
  have hc : ∀ G ∈ groups.filter (fun G => h ≤ (G.erase d).card), G.card = h := by
    intro G hG; exact hI.card G (Finset.mem_filter.1 hG).1
  have hqq : ∀ G ∈ groups.filter (fun G => h ≤ (G.erase d).card),
      IsQualified P (N.erase d) h G := by
    intro G hG
    have hG0 := (Finset.mem_filter.1 hG).1
    have hq0 := hI.qual G hG0
    refine ⟨hsub G hG, hq0.2.1, ?_⟩
    intro i hi
    have hNc : h ≤ (N.erase d).card :=
      hq0.2.1.trans (Finset.card_le_card (hsub G hG))
    have := localRadius_anti P (Finset.erase_subset d N) (hsub G hG hi) hNc (h := h)
    have := hq0.2.2 i hi
    linarith
  have hpw : PairwiseDisjoint (groups.filter (fun G => h ≤ (G.erase d).card)) := by
    intro G hG H hH hGH
    exact hI.pairwise G (Finset.mem_filter.1 hG).1 H (Finset.mem_filter.1 hH).1 hGH
  obtain ⟨h1, _, h3⟩ := ginv_union hsub hc hqq hpw hq
  exact ⟨h1, h3⟩

theorem deletion_inv {P : Problem Agent X} {k h : ℕ} {d : Agent}
    {before after : ReplacementState Agent X} (hI : SInv P k h before)
    (hph : ReplacementDeletionPhase P k h d before after) :
    SInv P k h after ∧ RecourseAtMost 1 before.centers after.centers ∧
      ∀ G ∈ after.groups \ before.groups.image (fun G => G.erase d),
        dist (P.ballCenter G) (P.nearestCenter d) ≤ 7 * P.ballRadius G := by
  obtain ⟨⟨hd, hpop⟩, hrest⟩ := hph
  dsimp only at hrest
  obtain ⟨fresh, hq, hgroups, hserv_s, hserv_f, hcent⟩ := hrest
  rw [hpop] at hq
  -- 1 ≤ h from the QGC run
  have hh : 1 ≤ h := (qgc_spec Finset.sdiff_subset hq).1
  rw [survivors_image hh hI.g.card] at hq hgroups
  obtain ⟨hG, hf⟩ := del_ginv hI.g hh hq
  have hbound : ∀ G ∈ fresh, dist (P.ballCenter G) (P.nearestCenter d) ≤
      7 * P.ballRadius G := by
    intro G hGf
    apply del_bound P h before.population before.groups d hd hI.g.sub hI.g.card hI.g.qual
      hI.g.maximal G _ (hf G hGf).2.2
    intro i hi G' hG' hiG'
    by_contra hdG'
    have hs : G' ∈ before.groups.filter (fun G => h ≤ (G.erase d).card) := by
      rw [Finset.mem_filter, Finset.erase_eq_of_notMem hdG', hI.g.card G' hG']
      exact ⟨hG', le_rfl⟩
    exact (Finset.mem_sdiff.1 ((hf G hGf).1 hi)).2 (mem_covered.2 ⟨G', hs, hiG'⟩)
  obtain ⟨c1, c2, c3, c4, c5⟩ := centers_update (k := k) (m := P.nearestCenter d)
    hI.feasible hI.card hgroups
    (fun G hGs => by
      have hGe := (survivors_erase hh hI.g.card G hGs).2
      have := hserv_s G hGs
      rw [hGe] at this
      rw [this]
      exact ⟨hI.serve_mem G (Finset.mem_filter.1 hGs).1,
        hI.serve_close G (Finset.mem_filter.1 hGs).1⟩)
    (fun G hGf => ⟨hserv_f G hGf, by
      have := hbound G hGf; have := P.ballRadius_nonneg G; linarith⟩)
    (P.nearestCenter_feasible d) hcent
  refine ⟨⟨by rw [hpop, hgroups]; exact hG, c1, c2, c3, c4⟩, c5, ?_⟩
  intro G hG
  rw [Finset.mem_sdiff, hgroups, Finset.mem_union] at hG
  rcases hG.1 with hGs | hGf
  · exfalso; apply hG.2
    rw [Finset.mem_image]
    exact ⟨G, (Finset.mem_filter.1 hGs).1, (survivors_erase hh hI.g.card G hGs).2⟩
  · exact hbound G hGf

/-! ### Initialization and rounds -/

theorem init_inv {P : Problem Agent X} {k h : ℕ} {s : ReplacementState Agent X}
    (hinit : IsReplacementInitialization P k h s) : SInv P k h s := by
  obtain ⟨hq, hserve, hsc, hC⟩ := hinit
  obtain ⟨_, hpw, hf, hmax⟩ := qgc_spec subset_rfl hq
  refine ⟨⟨fun G hG => (hf G hG).1, fun G hG => (hf G hG).2.1, fun G hG => (hf G hG).2.2,
    hpw, hmax⟩, ?_, ?_, hC.1, hC.2⟩
  · intro G hG
    exact hsc (Finset.mem_image_of_mem _ hG)
  · intro G hG
    rw [hserve G hG, dist_self]
    have := P.ballRadius_nonneg G
    linarith

theorem round_inv {P : Problem Agent X} {k h : ℕ} {r : ReplacementRound Agent X}
    (hI : SInv P k h r.before) (hr : IsReplacementRound P k h r) :
    SInv P k h r.afterInsertion ∧ SInv P k h r.after ∧
      RecourseAtMost 1 r.before.centers r.afterInsertion.centers ∧
      RecourseAtMost 1 r.afterInsertion.centers r.after.centers ∧
      (∀ G ∈ phase1Groups r,
        dist (P.ballCenter G) (P.nearestCenter r.added) ≤ 8 * P.ballRadius G) ∧
      (∀ G ∈ phase2Groups r,
        dist (P.ballCenter G) (P.nearestCenter r.deleted) ≤ 7 * P.ballRadius G) := by
  obtain ⟨_, _, h1, h2⟩ := hr
  obtain ⟨i1, i2, i3⟩ := insertion_inv hI h1
  obtain ⟨d1, d2, d3⟩ := deletion_inv i1 h2
  exact ⟨i1, d1, i2, d2, i3, d3⟩

theorem run_inv {P : Problem Agent X} {k : ℕ} (run : ReplacementExecution P k) :
    ∀ t, SInv P k run.h (run.round t).before := by
  intro t
  induction t with
  | zero => exact init_inv run.initial
  | succ t ih =>
    rw [run.continuous t]
    exact (round_inv ih (run.valid t)).2.1

theorem pf_of_inv {P : Problem Agent X} {k h : ℕ} {s : ReplacementState Agent X}
    (hI : SInv P k h s) : P.SatisfiesPF s.population s.centers 1 20 h := by
  have := pf_of_maximal P s.population s.centers h s.groups 8 (by norm_num)
    ⟨hI.g.pairwise, hI.g.qual, hI.g.maximal⟩
    (fun G hG => ⟨s.serve G, hI.serve_mem G hG, hI.serve_close G hG⟩)
  norm_num at this
  exact this

end RP

end DynamicPFClustering


-- ===== Solutions/R/Exist.lean =====



namespace DynamicPFClustering

namespace RP

variable {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]

theorem card_le_of_mul {c h k n : ℕ} (hh : 2 ≤ h) (hc : c * h ≤ n) (hn : n ≤ h * k + 1) :
    c ≤ k := by
  by_contra hck
  push Not at hck
  have h1 : (k + 1) * h ≤ c * h := Nat.mul_le_mul_right h hck
  nlinarith

theorem card_le_of_mul' {c h k n : ℕ} (hh : 1 ≤ h) (hc : c * h ≤ n) (hn : n ≤ h * k) :
    c ≤ k := by
  by_contra hck
  push Not at hck
  have h1 : (k + 1) * h ≤ c * h := Nat.mul_le_mul_right h hck
  nlinarith

theorem init_exists {P : Problem Agent X} {k h : ℕ} (N0 : Population Agent) (hh : 1 ≤ h)
    (hcard : N0.card ≤ h * k) (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) :
    ∃ s : ReplacementState Agent X, s.population = N0 ∧ IsReplacementInitialization P k h s := by
  obtain ⟨groups, hq⟩ := qgc_exists P N0 N0 h hh
  obtain ⟨_, hpw, hf, _⟩ := qgc_spec subset_rfl hq
  have hgc : groups.card ≤ k :=
    card_le_of_mul' hh (groups_card_mul_le (fun G hG => (hf G hG).1)
      (fun G hG => (hf G hG).2.1) hpw) hcard
  obtain ⟨C, hCf, hCc⟩ := henough
  set img := groups.image P.ballCenter with himg
  have himgc : img.card ≤ k := Finset.card_image_le.trans hgc
  have hk' : k ≤ (img ∪ C).card := hCc ▸ Finset.card_le_card Finset.subset_union_right
  obtain ⟨u, hiu, hu, huc⟩ := Finset.exists_subsuperset_card_eq Finset.subset_union_left
    himgc hk'
  refine ⟨⟨N0, groups, u, P.ballCenter⟩, rfl, hq, fun _ _ => rfl, hiu, ?_, huc⟩
  intro c hc
  rcases Finset.mem_union.1 (hu hc) with hc | hc
  · obtain ⟨G, _, rfl⟩ := Finset.mem_image.1 hc
    exact P.ballCenter_feasible G
  · exact hCf c hc

theorem ins_exists {P : Problem Agent X} {k h : ℕ} {before : ReplacementState Agent X}
    (hI : SInv P k h before) {a : Agent} (ha : a ∉ before.population) (hh : 2 ≤ h)
    (hcard : before.population.card ≤ h * k) :
    ∃ after : ReplacementState Agent X, ReplacementInsertionPhase P k h a before after ∧
      after.population = insert a before.population := by
  set N' := insert a before.population with hN'
  set survivors := before.groups.filter fun G => IsQualified P N' h G with hsurv
  obtain ⟨fresh, hq⟩ := qgc_exists P N' (N' \ covered survivors) h (by omega)
  obtain ⟨hG, _, hf⟩ := ins_ginv hI.g hq
  have hnotf : ∀ G ∈ survivors, G ∉ fresh := by
    intro G hGs hGf
    have hne : G.Nonempty := by rw [← Finset.card_pos, (hf G hGf).2.1]; omega
    exact not_mem_of_sub_sdiff (hf G hGf).1 hne hGs
  let serve' : Group Agent → X := fun G => if G ∈ fresh then P.nearestCenter a else before.serve G
  have hs1 : ∀ G ∈ survivors, serve' G = before.serve G := fun G hG => if_neg (hnotf G hG)
  have hs2 : ∀ G ∈ fresh, serve' G = P.nearestCenter a := fun G hG => if_pos hG
  by_cases hf0 : fresh = ∅
  · refine ⟨⟨N', survivors ∪ fresh, before.centers, serve'⟩, ⟨⟨ha, rfl⟩, ?_⟩, rfl⟩
    exact ⟨fresh, hq, rfl, hs1, hs2, Or.inl ⟨hf0, rfl⟩⟩
  have hfne : fresh.Nonempty := Finset.nonempty_iff_ne_empty.2 hf0
  by_cases hm : P.nearestCenter a ∈ before.centers
  · refine ⟨⟨N', survivors ∪ fresh, before.centers, serve'⟩, ⟨⟨ha, rfl⟩, ?_⟩, rfl⟩
    exact ⟨fresh, hq, rfl, hs1, hs2, Or.inr ⟨hfne, Or.inl ⟨hm, rfl⟩⟩⟩
  have hgc : (survivors ∪ fresh).card ≤ k := by
    apply card_le_of_mul hh (groups_card_mul_le hG.sub hG.card hG.pairwise)
    rw [Finset.card_insert_of_notMem ha]; omega
  have hlt : (servingCenters serve' (survivors ∪ fresh)).card <
      (insert (P.nearestCenter a) before.centers).card := by
    rw [Finset.card_insert_of_notMem hm, hI.card]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans hgc)
  obtain ⟨dr, hdr, hdreq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨⟨N', survivors ∪ fresh,
    (insert (P.nearestCenter a) before.centers).erase dr, serve'⟩, ⟨⟨ha, rfl⟩, ?_⟩, rfl⟩
  exact ⟨fresh, hq, rfl, hs1, hs2, Or.inr ⟨hfne, Or.inr ⟨hm, dr, hdr, hdreq, rfl⟩⟩⟩

theorem del_exists {P : Problem Agent X} {k h : ℕ} {before : ReplacementState Agent X}
    (hI : SInv P k h before) {d : Agent} (hd : d ∈ before.population) (hh : 1 ≤ h)
    (hcard : (before.population.erase d).card ≤ h * k) :
    ∃ after : ReplacementState Agent X, ReplacementDeletionPhase P k h d before after ∧
      after.population = before.population.erase d := by
  set N'' := before.population.erase d with hN''
  set survivors := before.groups.filter fun G => h ≤ (G.erase d).card with hsurv
  have himg : survivors.image (fun G => G.erase d) = survivors :=
    survivors_image hh hI.g.card
  obtain ⟨fresh, hq⟩ := qgc_exists P N''
    (N'' \ covered (survivors.image fun G => G.erase d)) h hh
  have hq' := hq
  rw [himg] at hq'
  obtain ⟨hG, hf⟩ := del_ginv hI.g hh hq'
  have hnotf : ∀ G ∈ survivors, G ∉ fresh := by
    intro G hGs hGf
    have hne : G.Nonempty := by rw [← Finset.card_pos, (hf G hGf).2.1]; omega
    exact not_mem_of_sub_sdiff (hf G hGf).1 hne hGs
  let serve' : Group Agent → X := fun G => if G ∈ fresh then P.nearestCenter d else before.serve G
  have hs1 : ∀ G ∈ survivors, serve' (G.erase d) = before.serve G := by
    intro G hG
    rw [(survivors_erase hh hI.g.card G hG).2]
    exact if_neg (hnotf G hG)
  have hs2 : ∀ G ∈ fresh, serve' G = P.nearestCenter d := fun G hG => if_pos hG
  by_cases hf0 : fresh = ∅
  · refine ⟨⟨N'', survivors.image (fun G => G.erase d) ∪ fresh, before.centers, serve'⟩,
      ⟨⟨hd, rfl⟩, ?_⟩, rfl⟩
    exact ⟨fresh, hq, rfl, hs1, hs2, Or.inl ⟨hf0, rfl⟩⟩
  have hfne : fresh.Nonempty := Finset.nonempty_iff_ne_empty.2 hf0
  by_cases hm : P.nearestCenter d ∈ before.centers
  · refine ⟨⟨N'', survivors.image (fun G => G.erase d) ∪ fresh, before.centers, serve'⟩,
      ⟨⟨hd, rfl⟩, ?_⟩, rfl⟩
    exact ⟨fresh, hq, rfl, hs1, hs2, Or.inr ⟨hfne, Or.inl ⟨hm, rfl⟩⟩⟩
  have hgc : (survivors.image (fun G => G.erase d) ∪ fresh).card ≤ k := by
    rw [himg]
    exact card_le_of_mul' hh (groups_card_mul_le hG.sub hG.card hG.pairwise) hcard
  have hlt : (servingCenters serve' (survivors.image (fun G => G.erase d) ∪ fresh)).card <
      (insert (P.nearestCenter d) before.centers).card := by
    rw [Finset.card_insert_of_notMem hm, hI.card]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans hgc)
  obtain ⟨dr, hdr, hdreq⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨⟨N'', survivors.image (fun G => G.erase d) ∪ fresh,
    (insert (P.nearestCenter d) before.centers).erase dr, serve'⟩, ⟨⟨hd, rfl⟩, ?_⟩, rfl⟩
  exact ⟨fresh, hq, rfl, hs1, hs2, Or.inr ⟨hfne, Or.inr ⟨hm, dr, hdr, hdreq, rfl⟩⟩⟩

/-- Building an infinite sequence from a step relation. -/
theorem chain_exists {S R : Type*} (good : ℕ → S → Prop) (rel : ℕ → S → R → Prop)
    (aft : R → S) (s0 : S) (h0 : good 0 s0)
    (hstep : ∀ t s, good t s → ∃ r, rel t s r ∧ good (t + 1) (aft r)) :
    ∃ f : ℕ → R, ∃ g : ℕ → S, g 0 = s0 ∧
      ∀ t, good t (g t) ∧ rel t (g t) (f t) ∧ g (t + 1) = aft (f t) := by
  let G : (t : ℕ) → {s : S // good t s} := fun t =>
    Nat.rec (motive := fun t => {s : S // good t s}) ⟨s0, h0⟩
      (fun t ih => ⟨aft (Classical.choose (hstep t ih.1 ih.2)),
        (Classical.choose_spec (hstep t ih.1 ih.2)).2⟩) t
  exact ⟨fun t => Classical.choose (hstep t (G t).1 (G t).2), fun t => (G t).1, rfl,
    fun t => ⟨(G t).2, (Classical.choose_spec (hstep t (G t).1 (G t).2)).1, rfl⟩⟩

theorem threshold_facts (n k : ℕ) (hk : 0 < k) (hn : k < n) :
    2 ≤ (n + k - 1) / k ∧ n ≤ (n + k - 1) / k * k := by
  refine ⟨(Nat.le_div_iff_mul_le hk).2 (by omega), ?_⟩
  have h1 := Nat.div_add_mod (n + k - 1) k
  have h2 := Nat.mod_lt (n + k - 1) hk
  generalize (n + k - 1) / k = q at h1 ⊢
  generalize (n + k - 1) % k = r at h1 h2
  rw [Nat.mul_comm] at h1
  omega

theorem exists_run {P : Problem Agent X} {k : ℕ} (hk : 0 < k) (Nseq : ℕ → Population Agent)
    (hstream : IsReplacementStream Nseq) (hlarge : k < (Nseq 0).card)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) :
    ∃ run : ReplacementExecution P k, ∀ t, (run.round t).before.population = Nseq t := by
  set h := Problem.proportionalThreshold (Nseq 0) k with hdef
  obtain ⟨hh2, hhk⟩ := threshold_facts (Nseq 0).card k hk hlarge
  have hhk' : (Nseq 0).card ≤ h * k := hhk
  have hh2' : 2 ≤ h := hh2
  have hcardN : ∀ t, (Nseq t).card = (Nseq 0).card := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      obtain ⟨d, a, hd, ha, heq⟩ := hstream t
      have had : a ≠ d := fun h' => ha (h' ▸ hd)
      rw [heq, Finset.card_insert_of_notMem (fun h' => ha (Finset.mem_of_mem_erase h')),
        Finset.card_erase_of_mem hd, ← ih]
      have : 0 < (Nseq t).card := Finset.card_pos.2 ⟨d, hd⟩
      omega
  obtain ⟨s0, hs0p, hs0⟩ := init_exists (Nseq 0) (by omega) hhk' henough
  let good : ℕ → ReplacementState Agent X → Prop := fun t s =>
    SInv P k h s ∧ s.population = Nseq t
  let rel : ℕ → ReplacementState Agent X → ReplacementRound Agent X → Prop := fun _ s r =>
    r.before = s ∧ IsReplacementRound P k h r
  have hstep : ∀ t s, good t s → ∃ r, rel t s r ∧ good (t + 1) r.after := by
    rintro t s ⟨hI, hpop⟩
    obtain ⟨d, a, hd, ha, heq⟩ := hstream t
    rw [← hpop] at hd ha
    obtain ⟨mid, hmid, hmidp⟩ := ins_exists hI ha hh2' (by rw [hpop, hcardN t]; exact hhk')
    have hImid := (insertion_inv hI hmid).1
    have hdm : d ∈ mid.population := by rw [hmidp]; exact Finset.mem_insert_of_mem hd
    obtain ⟨aft, haft, haftp⟩ := del_exists hImid hdm (by omega)
      (by
        rw [hmidp, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hd),
          Finset.card_insert_of_notMem ha, hpop, hcardN t]
        omega)
    have hIaft := (deletion_inv hImid haft).1
    refine ⟨⟨s, mid, aft, a, d⟩, ⟨rfl, hd, ha, hmid, haft⟩, hIaft, ?_⟩
    show aft.population = Nseq (t + 1)
    rw [haftp, hmidp, heq, hpop]
    have had : a ≠ d := fun h' => ha (h' ▸ hd)
    exact Finset.erase_insert_of_ne had
  obtain ⟨f, g, hg0, hfg⟩ := chain_exists good rel ReplacementRound.after s0
    ⟨init_inv hs0, hs0p⟩ hstep
  have hbefore : ∀ t, (f t).before = g t := fun t => (hfg t).2.1.1
  refine ⟨ReplacementExecution.mk h f hk ?_ ?_ (fun t => (hfg t).2.1.2) ?_, ?_⟩
  · rw [hbefore 0, hg0, hs0p]
  · rw [hbefore 0, hg0]; exact hs0
  · intro t; rw [hbefore (t + 1)]; exact (hfg t).2.2
  · intro t; rw [hbefore t]; exact (hfg t).1.2

end RP

end DynamicPFClustering


-- ===== Solutions/R/Main.lean =====



namespace DynamicPFClustering

theorem thm43_main {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (k : ℕ) (N0 : Population Agent)
    (hk : 0 < k) (hN0 : N0.Nonempty) (hlarge : k < N0.card)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) :
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsReplacementStream Nseq →
      ∃ run : ReplacementExecution P k, ∀ t, (run.round t).before.population = Nseq t) ∧
    ∀ run : ReplacementExecution P k, (run.round 0).before.population = N0 →
      (P.SatisfiesPF (run.round 0).before.population (run.round 0).before.centers 1 20 run.h) ∧
      ∀ t,
        P.IsCenterSolution (run.round t).after.centers k ∧
        P.SatisfiesPF (run.round t).after.population (run.round t).after.centers 1 20 run.h ∧
        RecourseAtMost 1 (run.round t).before.centers (run.round t).afterInsertion.centers ∧
        RecourseAtMost 1 (run.round t).afterInsertion.centers (run.round t).after.centers ∧
        RecourseAtMost 2 (run.round t).before.centers (run.round t).after.centers := by
  refine ⟨fun Nseq h0 hs => RP.exists_run hk Nseq hs (h0 ▸ hlarge) henough, ?_⟩
  intro run _
  refine ⟨RP.pf_of_inv (RP.run_inv run 0), fun t => ?_⟩
  obtain ⟨_, hI, r1, r2, _, _⟩ := RP.round_inv (RP.run_inv run t) (run.valid t)
  exact ⟨⟨hI.feasible, hI.card⟩, RP.pf_of_inv hI, r1, r2, RP.recourse_two r1 r2⟩

end DynamicPFClustering


open DynamicPFClustering in
theorem solution {Agent X : Type*} [DecidableEq Agent] [MetricSpace X] [DecidableEq X]
    (P : Problem Agent X) (k : ℕ) (N0 : Population Agent)
    (hk : 0 < k) (hN0 : N0.Nonempty) (hlarge : k < N0.card)
    (henough : ∃ C : CenterSet X, P.IsCenterSolution C k) :
    (∀ Nseq : ℕ → Population Agent, Nseq 0 = N0 → IsReplacementStream Nseq →
      ∃ run : ReplacementExecution P k, ∀ t, (run.round t).before.population = Nseq t) ∧
    ∀ run : ReplacementExecution P k, (run.round 0).before.population = N0 →
      (P.SatisfiesPF (run.round 0).before.population (run.round 0).before.centers 1 20 run.h) ∧
      ∀ t,
        P.IsCenterSolution (run.round t).after.centers k ∧
        P.SatisfiesPF (run.round t).after.population (run.round t).after.centers 1 20 run.h ∧
        RecourseAtMost 1 (run.round t).before.centers (run.round t).afterInsertion.centers ∧
        RecourseAtMost 1 (run.round t).afterInsertion.centers (run.round t).after.centers ∧
        RecourseAtMost 2 (run.round t).before.centers (run.round t).after.centers :=
  DynamicPFClustering.thm43_main P k N0 hk hN0 hlarge henough
