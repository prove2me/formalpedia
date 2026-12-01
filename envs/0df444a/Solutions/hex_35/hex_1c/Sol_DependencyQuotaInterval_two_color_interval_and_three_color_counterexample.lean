-- Prove2me | solution 1 for DependencyQuotaInterval.two_color_interval_and_three_color_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T19:33:46.91275+00:00
-- url     : https://prove2.me/submissions/baa8e42b-457e-471c-8d0e-aaa6f83347b7

import Definitions.hex_9a.hex_8c.Def_T69S03QuotaInterval
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

namespace DependencyQuotaInterval

/-- In the fixed three-color example, green feasibility forces the quota to
be at most the total number of green vertices. -/
theorem threeColorExample_green_quota_le_two (greenCount : ℕ)
    (h : threeColorExampleFeasible greenCount) : greenCount ≤ 2 := by
  obtain ⟨S, _, hquota⟩ := h
  have hgreen : (S.filter (fun v => chainColor v = 1)).card = greenCount := by
    simpa [threeColorQuota] using hquota 1
  have hsubset : S.filter (fun v => chainColor v = 1) ⊆ {greenOne, greenTwo} := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    rcases hv with ⟨_, hv⟩
    fin_cases v <;> simp [chainColor, redA, redB, greenOne, greenTwo] at hv ⊢
  rw [← hgreen]
  calc
    (S.filter (fun v => chainColor v = 1)).card ≤ ({greenOne, greenTwo} : Finset ChainVertex).card :=
      Finset.card_le_card hsubset
    _ ≤ 2 := by simp [greenOne, greenTwo]

/-- The six-vertex counterexample attains green quotas zero and two. -/
theorem threeColorExample_zero : threeColorExampleFeasible 0 := by
  classical
  refine ⟨{redB, blueB}, ?_, ?_⟩
  · intro u v huv hv
    fin_cases u <;> fin_cases v <;>
      simp_all [threeColorExample, chainPrerequisite, redA, redB, greenOne, greenTwo, blueA, blueB]
  · intro c
    fin_cases c <;> decide

theorem threeColorExample_two : threeColorExampleFeasible 2 := by
  classical
  refine ⟨{redA, greenOne, greenTwo, blueA}, ?_, ?_⟩
  · intro u v huv hv
    fin_cases u <;> fin_cases v <;>
      simp_all [threeColorExample, chainPrerequisite, redA, redB, greenOne, greenTwo, blueA, blueB]
  · intro c
    fin_cases c <;> decide

theorem threeColorExample_not_one : ¬ threeColorExampleFeasible 1 := by
  unfold threeColorExampleFeasible QuotaSlice IsPrerequisiteClosed
  change ¬ ∃ S : Finset ChainVertex,
    (∀ u v, chainPrerequisite u v → v ∈ S → u ∈ S) ∧
      ∀ c : ChainColor, (S.filter fun v => chainColor v = c).card = threeColorQuota 1 c
  unfold chainPrerequisite
  decide

theorem threeColorExample_iff (greenCount : ℕ) :
    threeColorExampleFeasible greenCount ↔ greenCount = 0 ∨ greenCount = 2 := by
  constructor
  · intro h
    have hbound := threeColorExample_green_quota_le_two greenCount h
    rcases greenCount with _ | n
    · exact Or.inl rfl
    · rcases n with _ | n
      · exact (threeColorExample_not_one h).elim
      · rcases n with _ | n
        · exact Or.inr rfl
        · omega
  · rintro (rfl | rfl)
    · exact threeColorExample_zero
    · exact threeColorExample_two

/-- Exchanging the latest element exclusive to `S` for the earliest element
exclusive to `T` preserves prerequisite-closure. -/
theorem closed_exchange
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (S T : Finset V)
    (hS : IsPrerequisiteClosed G S) (hT : IsPrerequisiteClosed G T)
    (u v : V) (huT : u ∉ T)
    (hvT : v ∈ T)
    (huMax : ∀ x ∈ S \ T, G.rank x ≤ G.rank u)
    (hvMin : ∀ x ∈ T \ S, G.rank v ≤ G.rank x) :
    IsPrerequisiteClosed G (insert v (S.erase u)) := by
  intro a b hab hb
  by_cases hbv : b = v
  · subst b
    have haT : a ∈ T := hT a v hab hvT
    by_cases hau : a = u
    · subst a
      exact False.elim (huT haT)
    · have haS : a ∈ S := by
        by_contra haS
        have haDiff : a ∈ T \ S := Finset.mem_sdiff.mpr ⟨haT, haS⟩
        have hmin := hvMin a haDiff
        have hlt := G.rank_lt a v hab
        omega
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hau, haS⟩))
  · have hbS : b ∈ S := by
      rcases Finset.mem_insert.mp hb with h | h
      · exact False.elim (hbv h)
      · exact (Finset.mem_erase.mp h).2
    have hbU : b ≠ u := by
      intro hbu
      subst b
      rcases Finset.mem_insert.mp hb with h | h
      · exact hbv h
      · exact (Finset.mem_erase.mp h).1 rfl
    have haS := hS a b hab hbS
    by_cases hau : a = u
    · subst a
      have hbT : b ∉ T := by
        intro hbT
        exact huT (hT u b hab hbT)
      have hbDiff : b ∈ S \ T := Finset.mem_sdiff.mpr ⟨hbS, hbT⟩
      have hmax := huMax b hbDiff
      have hlt := G.rank_lt u b hab
      omega
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hau, haS⟩))
theorem closed_exchange_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (u v : V) (huS : u ∈ S) (hvS : v ∉ S) :
    (insert v (S.erase u)).card = S.card := by
  have hvErase : v ∉ S.erase u := fun h => hvS (Finset.mem_of_mem_erase h)
  rw [Finset.card_insert_of_notMem hvErase]
  exact Finset.card_erase_add_one huS
theorem closed_exchange_exists
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (S T : Finset V)
    (hS : IsPrerequisiteClosed G S) (hT : IsPrerequisiteClosed G T)
    (hcard : S.card = T.card) (hneq : S ≠ T) :
    ∃ u ∈ S \ T, ∃ v ∈ T \ S,
      IsPrerequisiteClosed G (insert v (S.erase u)) ∧
      (insert v (S.erase u)).card = S.card := by
  classical
  have hdiffCard := Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
  have hSdiff : (S \ T).Nonempty := by
    by_contra h
    have hsub : S ⊆ T := by
      intro x hx
      by_contra hxt
      exact h ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxt⟩⟩
    have hTsub : T ⊆ S := by
      intro x hx
      by_contra hxs
      have hTdiff : (T \ S).Nonempty := ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxs⟩⟩
      have hposT : 0 < (T \ S).card := Finset.card_pos.mpr hTdiff
      have hposS : 0 < (S \ T).card := by
        rw [hdiffCard]
        omega
      exact h (Finset.card_pos.mp hposS)
    exact hneq (Finset.Subset.antisymm hsub hTsub)
  have hTdiff : (T \ S).Nonempty := by
    apply Finset.card_pos.mp
    rw [← hdiffCard]
    exact Finset.card_pos.mpr hSdiff
  obtain ⟨u, hu, huMax⟩ := Finset.exists_max_image (S \ T) G.rank hSdiff
  obtain ⟨v, hv, hvMin⟩ := Finset.exists_min_image (T \ S) G.rank hTdiff
  have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
  have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
  have hvT : v ∈ T := (Finset.mem_sdiff.mp hv).1
  have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
  refine ⟨u, hu, v, hv, ?_, ?_⟩
  · exact closed_exchange G S T hS hT u v huT hvT
      (fun x hx => huMax x hx) (fun x hx => hvMin x hx)
  · exact closed_exchange_card S u v huS hvS
theorem closed_exchange_difference_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (S T : Finset V) (u v : V)
    (hu : u ∈ S \ T) (hv : v ∈ T \ S) :
    (insert v (S.erase u) \ T).card + 1 = (S \ T).card := by
  have hset : insert v (S.erase u) \ T = (S \ T).erase u := by
    ext x
    by_cases hxv : x = v <;>
      simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, hxv,
        (Finset.mem_sdiff.mp hv).1, and_assoc]
  rw [hset]
  exact Finset.card_erase_add_one hu
theorem exchange_red_card_change_at_most_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (u v : V) (isRed : V → Bool)
    (huS : u ∈ S) (hvS : v ∉ S) :
    (S.filter (fun x => isRed x)).card ≤ ((insert v (S.erase u)).filter (fun x => isRed x)).card + 1 ∧
    ((insert v (S.erase u)).filter (fun x => isRed x)).card ≤ (S.filter (fun x => isRed x)).card + 1 := by
  classical
  by_cases huR : isRed u
  · by_cases hvR : isRed v
    · simp [Finset.filter_insert, Finset.filter_erase, huS, hvS, huR, hvR] <;> omega
    · simp [Finset.filter_insert, Finset.filter_erase, huS, hvS, huR, hvR] <;> omega
  · by_cases hvR : isRed v
    · simp [Finset.filter_insert, Finset.filter_erase, huS, hvS, huR, hvR] <;> omega
    · simp [Finset.filter_insert, Finset.filter_erase, huS, hvS, huR, hvR] <;> omega
def redCount {V : Type*} [Fintype V] [DecidableEq V]
    (isRed : V → Bool) (S : Finset V) : ℕ :=
  (S.filter fun x => isRed x).card

theorem closed_equal_card_red_interval
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (isRed : V → Bool) :
    ∀ n S T, IsPrerequisiteClosed G S → IsPrerequisiteClosed G T →
      S.card = T.card → (S \ T).card = n →
      ∀ r, redCount isRed S ≤ r → r ≤ redCount isRed T →
        ∃ U, IsPrerequisiteClosed G U ∧ U.card = S.card ∧ redCount isRed U = r := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S T hS hT hcard hdiff r hlow hhigh
    by_cases hn : n = 0
    ·
      have hdiffZero : (S \ T).card = 0 := by rw [hdiff]; exact hn
      have hSempty : S \ T = ∅ := Finset.card_eq_zero.mp hdiffZero
      have hdiffCard := Finset.card_sdiff_eq_card_sdiff_iff.mpr hcard
      have hTempty : T \ S = ∅ := by
        apply Finset.card_eq_zero.mp
        rw [← hdiffCard, hdiffZero]
      have hST : S = T := by
        apply Finset.Subset.antisymm
        · intro x hx
          by_contra hxt
          have : x ∈ S \ T := Finset.mem_sdiff.mpr ⟨hx, hxt⟩
          simpa [hSempty] using this
        · intro x hx
          by_contra hxs
          have : x ∈ T \ S := Finset.mem_sdiff.mpr ⟨hx, hxs⟩
          simpa [hTempty] using this
      subst T
      refine ⟨S, hS, rfl, ?_⟩
      have : redCount isRed S ≤ r ∧ r ≤ redCount isRed S := ⟨hlow, hhigh⟩
      omega
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hneq : S ≠ T := by
        intro h
        subst T
        simp at hdiff
        omega
      obtain ⟨u, hu, v, hv, hclosed, hsameCard⟩ :=
        closed_exchange_exists G S T hS hT hcard hneq
      let S' := insert v (S.erase u)
      have hS'diff : (S' \ T).card + 1 = n := by
        dsimp [S']
        rw [← hdiff]
        exact closed_exchange_difference_card S T u v hu hv
      have hS'card : S'.card = S.card := hsameCard
      have hS'red := exchange_red_card_change_at_most_one S u v isRed
        ((Finset.mem_sdiff.mp hu).1) ((Finset.mem_sdiff.mp hv).2)
      by_cases hrS : redCount isRed S = r
      · exact ⟨S, hS, rfl, hrS⟩
      · have hlt : redCount isRed S < r := by omega
        by_cases hreach : r ≤ redCount isRed S'
        · have hstep : redCount isRed S' = r := by
            rcases hS'red with ⟨hleft, hright⟩
            change redCount isRed S ≤ redCount isRed (insert v (S.erase u)) + 1 at hleft
            change redCount isRed (insert v (S.erase u)) ≤ redCount isRed S + 1 at hright
            change r ≤ redCount isRed S' at hreach
            change redCount isRed S' = r
            dsimp [S'] at *
            omega
          exact ⟨S', hclosed, hS'card, hstep⟩
        · have hdiff' : (S' \ T).card < n := by omega
          have hrecursive := ih (S' \ T).card hdiff' S' T hclosed hT
            (hS'card.trans hcard) (by omega) r (by omega) hhigh
          obtain ⟨U, hU, hUcard, hUred⟩ := hrecursive
          exact ⟨U, hU, hUcard.trans hS'card, hUred⟩
theorem closed_add_min_rank
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (S : Finset V)
    (hS : IsPrerequisiteClosed G S) (x : V) (hx : x ∈ Finset.univ \ S)
    (hmin : ∀ y ∈ Finset.univ \ S, G.rank x ≤ G.rank y) :
    IsPrerequisiteClosed G (insert x S) := by
  intro a b hab hb
  rcases Finset.mem_insert.mp hb with hbx | hbS
  · subst b
    by_cases haS : a ∈ S
    · exact Finset.mem_insert.mpr (Or.inr haS)
    · have haComp : a ∈ Finset.univ \ S :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, haS⟩
      have hmin' := hmin a haComp
      have hlt := G.rank_lt a x hab
      omega
  · exact Finset.mem_insert.mpr (Or.inr (hS a b hab hbS))

theorem closed_remove_max_rank
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (S : Finset V)
    (hS : IsPrerequisiteClosed G S) (x : V) (hx : x ∈ S)
    (hmax : ∀ y ∈ S, G.rank y ≤ G.rank x) :
    IsPrerequisiteClosed G (S.erase x) := by
  intro a b hab hb
  have hbS := (Finset.mem_erase.mp hb).2
  have haS := hS a b hab hbS
  by_cases hax : a = x
  · subst a
    have hlt := G.rank_lt x b hab
    have hmax' := hmax b hbS
    omega
  · exact Finset.mem_erase.mpr ⟨hax, haS⟩
theorem closed_extend_to_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (t : ℕ) :
    ∀ d S, t - S.card = d → IsPrerequisiteClosed G S →
      S.card ≤ t → t ≤ Fintype.card V →
      ∃ U, IsPrerequisiteClosed G U ∧ S ⊆ U ∧ U.card = t := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro S hdiff hS hle ht
    by_cases hd : d = 0
    · have hcard : S.card = t := by omega
      exact ⟨S, hS, Finset.Subset.rfl, hcard⟩
    · have hlt : S.card < t := by omega
      have hcomp : (Finset.univ \ S).Nonempty := by
        by_contra hempty
        have hsub : Finset.univ ⊆ S := by
          intro x hx
          by_contra hxS
          exact hempty ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxS⟩⟩
        have hfull : S = Finset.univ :=
          Finset.Subset.antisymm (Finset.subset_univ S) hsub
        have hScard : S.card = Fintype.card V := by simp [hfull]
        omega
      obtain ⟨x, hx, hmin⟩ :=
        Finset.exists_min_image (Finset.univ \ S) G.rank hcomp
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      let S' := insert x S
      have hS' : IsPrerequisiteClosed G S' :=
        closed_add_min_rank G S hS x hx (fun y hy => hmin y hy)
      have hS'card : S'.card = S.card + 1 := by
        simp [S', hxS]
      have hS'le : S'.card ≤ t := by omega
      have hdiff' : t - S'.card < d := by omega
      obtain ⟨U, hU, hSU', hUcard⟩ :=
        ih (t - S'.card) hdiff' S' (by omega) hS' hS'le ht
      refine ⟨U, hU, ?_, hUcard⟩
      exact Finset.Subset.trans (Finset.subset_insert x S) hSU'
theorem closed_shrink_to_card
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : FiniteDependencyDAG V) (t : ℕ) :
    ∀ d S, S.card - t = d → IsPrerequisiteClosed G S →
      t ≤ S.card → ∃ U, IsPrerequisiteClosed G U ∧ U ⊆ S ∧ U.card = t := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro S hdiff hS hle
    by_cases hd : d = 0
    · have hcard : S.card = t := by omega
      exact ⟨S, hS, Finset.Subset.rfl, hcard⟩
    · have hlt : t < S.card := by omega
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image S G.rank (Finset.nonempty_iff_ne_empty.mpr (by
        intro hempty
        have : S.card = 0 := by simp [hempty]
        omega))
      let S' := S.erase x
      have hS' : IsPrerequisiteClosed G S' :=
        closed_remove_max_rank G S hS x hx hmax
      have hS'card : S'.card + 1 = S.card := by
        dsimp [S']
        exact Finset.card_erase_add_one hx
      have hS'le : t ≤ S'.card := by omega
      have hdiff' : S'.card - t < d := by omega
      obtain ⟨U, hU, hUS', hUcard⟩ :=
        ih (S'.card - t) hdiff' S' (by omega) hS' hS'le
      refine ⟨U, hU, ?_, hUcard⟩
      exact Finset.Subset.trans hUS' (by
        intro y hy
        exact (Finset.mem_erase.mp hy).2)


theorem card_red_blue_split
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (isRed : V → Bool) :
    redCount isRed S + (S.filter fun x => !(isRed x)).card = S.card := by
  classical
  simpa [redCount] using
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun x => isRed x = true))

theorem two_color_quota_has_no_gaps :
    ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : FiniteDependencyDAG V) (isRed : V → Bool) (redQuota : ℕ),
      HasNoGaps G isRed redQuota := by
  intro V _ _ G isRed redQuota b₁ b₂ h₁ h₂ horder b hb₁ hb₂
  obtain ⟨S₁, hS₁, hred₁, hblue₁⟩ := h₁
  obtain ⟨S₂, hS₂, hred₂, hblue₂⟩ := h₂
  have hsplit₁ := card_red_blue_split S₁ isRed
  have hsplit₂ := card_red_blue_split S₂ isRed
  have hS₁card : S₁.card = redQuota + b₁ := by
    dsimp [redCount] at hsplit₁
    rw [hred₁, hblue₁] at hsplit₁
    omega
  have hS₂card : S₂.card = redQuota + b₂ := by
    dsimp [redCount] at hsplit₂
    rw [hred₂, hblue₂] at hsplit₂
    omega
  let t := redQuota + b
  have hS₁le : S₁.card ≤ t := by dsimp [t]; omega
  have htS₂ : t ≤ S₂.card := by dsimp [t]; omega
  have htUniverse : t ≤ Fintype.card V := by
    have hcardU := Finset.card_le_card (Finset.subset_univ S₂)
    simpa using htS₂.trans (by simpa using hcardU)
  obtain ⟨A, hA, hS₁A, hAcard⟩ :=
    closed_extend_to_card G t (t - S₁.card) S₁ (by rfl) hS₁ hS₁le htUniverse
  obtain ⟨B, hB, hBS₂, hBcard⟩ :=
    closed_shrink_to_card G t (S₂.card - t) S₂ (by rfl) hS₂ htS₂
  have hredB : redCount isRed B ≤ redQuota := by
    have hmono : redCount isRed B ≤ redCount isRed S₂ :=
      Finset.card_le_card (Finset.filter_subset_filter (fun x => isRed x) hBS₂)
    dsimp [redCount] at hmono
    rw [hred₂] at hmono
    exact hmono
  have hredA : redQuota ≤ redCount isRed A := by
    have hmono : redCount isRed S₁ ≤ redCount isRed A :=
      Finset.card_le_card (Finset.filter_subset_filter (fun x => isRed x) hS₁A)
    dsimp [redCount] at hmono
    rw [hred₁] at hmono
    exact hmono
  have hdiff : (B \ A).card = (B \ A).card := rfl
  obtain ⟨U, hU, hUcard, hUred⟩ :=
    closed_equal_card_red_interval G isRed (B \ A).card B A hB hA
      (hBcard.trans hAcard.symm) hdiff redQuota hredB hredA
  refine ⟨U, hU, ?_, ?_⟩
  · exact hUred
  · have hsplitU := card_red_blue_split U isRed
    change redCount isRed U + (U.filter fun x => !(isRed x)).card = U.card at hsplitU
    rw [hUred, hUcard, hBcard] at hsplitU
    dsimp [t] at hsplitU
    omega

/-- Full original two-color interval and three-color counterexample claim. -/
theorem fullClaimProof :
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : FiniteDependencyDAG V) (isRed : V → Bool) (redQuota : ℕ),
      HasNoGaps G isRed redQuota) ∧
    (∀ greenCount : ℕ,
      threeColorExampleFeasible greenCount ↔ greenCount = 0 ∨ greenCount = 2) :=
  ⟨two_color_quota_has_no_gaps, threeColorExample_iff⟩

#print axioms fullClaimProof
#print axioms closed_equal_card_red_interval
#print axioms closed_extend_to_card
#print axioms closed_shrink_to_card
#print axioms two_color_quota_has_no_gaps





#print axioms closed_exchange
#print axioms closed_exchange_card



#print axioms threeColorExample_iff
#print axioms threeColorExample_green_quota_le_two

end DependencyQuotaInterval

theorem solution :
    (∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : DependencyQuotaInterval.FiniteDependencyDAG V)
      (isRed : V → Bool) (redQuota : ℕ),
      DependencyQuotaInterval.HasNoGaps G isRed redQuota) ∧
    (∀ greenCount : ℕ,
      DependencyQuotaInterval.threeColorExampleFeasible greenCount ↔
        greenCount = 0 ∨ greenCount = 2) :=
  DependencyQuotaInterval.fullClaimProof

#print axioms solution
