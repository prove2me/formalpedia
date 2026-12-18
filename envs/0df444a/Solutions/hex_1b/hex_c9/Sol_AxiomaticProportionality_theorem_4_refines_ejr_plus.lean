-- Prove2me | solution 1 for AxiomaticProportionality.theorem_4_refines_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:04:57.702357+00:00
-- url     : https://prove2.me/submissions/3b2dec25-468c-4769-84bd-ef957b0f19f9

import Mathlib
import Definitions.hex_a8.hex_80.Def_AxiomaticProportionality_PartyList
import Definitions.hex_a6.hex_c0.Def_AxiomaticProportionality_Axioms
import Definitions.hex_de.hex_f9.Def_AxiomaticProportionality_JRNotions

open AxiomaticProportionality

namespace AP_T2

theorem restrict_restrict (I : Instance) (X Y : Finset ℕ) (hX : I.k ≤ X.card)
    (hY : (I.restrict X hX).k ≤ Y.card) (hYX : Y ⊆ X) (h : I.k ≤ Y.card) :
    (I.restrict X hX).restrict Y hY = I.restrict Y h := by
  simp only [Instance.restrict]
  congr 1
  funext i
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hYX]

theorem restrict_self (I : Instance) (h : I.k ≤ I.C.card) : I.restrict I.C h = I := by
  cases I with
  | mk n n_pos C A A_subset k k_pos k_le_card =>
    simp only [Instance.restrict, Instance.mk.injEq, heq_eq_eq, true_and]
    exact ⟨funext fun i => Finset.inter_eq_left.mpr (A_subset i), trivial⟩

/-- Iterated independence of losers. -/
theorem IL_iter (f : ProportionalityNotion) (hIL : IndependenceOfLosers f) :
    ∀ (m : ℕ) (I : Instance) (W C' : Finset ℕ), (I.C \ C').card = m → W ∈ f I → W ⊆ C' →
      C' ⊆ I.C → ∀ h : I.k ≤ C'.card, W ∈ f (I.restrict C' h) := by
  intro m
  induction m with
  | zero =>
    intro I W C' hm hW hWC hCC h
    have hC : C' = I.C := by
      apply le_antisymm hCC
      intro x hx
      by_contra hx'
      have : x ∈ I.C \ C' := Finset.mem_sdiff.mpr ⟨hx, hx'⟩
      rw [Finset.card_eq_zero.mp hm] at this
      simp at this
    subst hC
    rw [restrict_self]
    exact hW
  | succ m ih =>
    intro I W C' hm hW hWC hCC h
    obtain ⟨d, hd⟩ : (I.C \ C').Nonempty := by
      rw [← Finset.card_pos, hm]; omega
    have hd1 := Finset.mem_sdiff.mp hd
    have hdW : d ∉ W := fun h' => hd1.2 (hWC h')
    have hCe : C' ⊆ I.C.erase d := fun x hx =>
      Finset.mem_erase.mpr ⟨fun hxd => hd1.2 (hxd ▸ hx), hCC hx⟩
    have h1 : I.k ≤ (I.C.erase d).card := h.trans (Finset.card_le_card hCe)
    have hW1 : W ∈ f (I.restrict (I.C.erase d) h1) :=
      hIL I W hW d (Finset.mem_sdiff.mpr ⟨hd1.1, hdW⟩) h1
    have hm1 : ((I.restrict (I.C.erase d) h1).C \ C').card = m := by
      show (I.C.erase d \ C').card = m
      have : I.C.erase d \ C' = (I.C \ C').erase d := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem hd, hm]; rfl
    have := ih (I.restrict (I.C.erase d) h1) W C' hm1 hW1 hWC hCe h
    rwa [restrict_restrict I (I.C.erase d) C' h1 h hCe h] at this

theorem mem_supporters (I : Instance) (c : ℕ) (i : Fin I.n) :
    i ∈ I.supporters c ↔ c ∈ I.A i := by simp [Instance.supporters]

theorem mem_partyVoters (I : Instance) (i j : Fin I.n) :
    j ∈ I.partyVoters i ↔ I.A j = I.A i := by simp [Instance.partyVoters]

theorem mem_ofPred {P : (I : Instance) → Finset ℕ → Prop} {I : Instance} {W : Finset ℕ} :
    W ∈ (ProportionalityNotion.ofPred P) I ↔ I.IsCommittee W ∧ P I W := Iff.rfl

/-- On a party-list instance, PJR+ committees satisfy lower quota. -/
theorem pjrPlus_LQ (I : Instance) (hI : I.IsPartyList) (W : Finset ℕ)
    (hW : I.IsCommittee W) (hP : I.PJRPlusCond W) : W ∈ I.LQ := by
  refine ⟨hW, fun i => ?_⟩
  by_contra hlt
  push Not at hlt
  set q := I.k * (I.partyVoters i).card / I.n with hq
  have hlt1 : (W ∩ I.A i).card < q := lt_of_lt_of_le hlt (min_le_left _ _)
  have hlt2 : (W ∩ I.A i).card < (I.A i).card := lt_of_lt_of_le hlt (min_le_right _ _)
  -- an unelected candidate of the party
  obtain ⟨c, hcA, hcW⟩ : ∃ c ∈ I.A i, c ∉ W := by
    by_contra hcon
    push Not at hcon
    have : I.A i ⊆ W ∩ I.A i := fun x hx => Finset.mem_inter.mpr ⟨hcon x hx, hx⟩
    exact absurd (Finset.card_le_card this) (by omega)
  set ℓ := (W ∩ I.A i).card + 1 with hℓ
  have hlarge : ℓ * I.n ≤ I.k * (I.partyVoters i).card := by
    have := (Nat.le_div_iff_mul_le I.n_pos).mp (show ℓ ≤ q by omega)
    exact this
  have hcard : (I.partyVoters i).card ≤ I.n := by
    simpa using Finset.card_le_univ (I.partyVoters i)
  have hℓk : ℓ ≤ I.k := by
    have h1 : ℓ * I.n ≤ I.k * I.n := hlarge.trans (Nat.mul_le_mul_left _ hcard)
    exact Nat.le_of_mul_le_mul_right h1 I.n_pos
  have hsub : I.partyVoters i ⊆ I.supporters c := by
    intro j hj
    simp only [Instance.partyVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Instance.supporters, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hj]; exact hcA
  have hc : c ∈ I.C \ W := Finset.mem_sdiff.mpr ⟨I.A_subset i hcA, hcW⟩
  have key := hP ℓ (by omega) hℓk c hc (I.partyVoters i) hsub hlarge
  have hgw : I.groupWinners W (I.partyVoters i) ⊆ W ∩ I.A i := by
    intro x hx
    simp only [Instance.groupWinners, Finset.mem_biUnion, Finset.mem_inter] at hx
    obtain ⟨j, hj, hxA, hxW⟩ := hx
    simp only [Instance.partyVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [hj] at hxA
    exact Finset.mem_inter.mpr ⟨hxW, hxA⟩
  have := Finset.card_le_card hgw
  omega

theorem pjrPlus_of_ejrPlus (I : Instance) (W : Finset ℕ) (h : I.EJRPlusCond W) :
    I.PJRPlusCond W := by
  intro ℓ h1 h2 c hc N' hN' hL
  obtain ⟨i, hi, hiW⟩ := h ℓ h1 h2 c hc N' hN' hL
  refine hiW.trans (Finset.card_le_card ?_)
  intro x hx
  simp only [Instance.groupWinners, Finset.mem_biUnion]
  exact ⟨i, hi, hx⟩

theorem nonempty_of_large (I : Instance) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (N' : Finset (Fin I.n))
    (hL : I.IsLarge ℓ N') : N'.Nonempty := by
  rw [← Finset.card_pos]
  by_contra h0
  push Not at h0
  have h0' : N'.card = 0 := by omega
  unfold Instance.IsLarge at hL
  rw [h0', Nat.mul_zero] at hL
  have := Nat.mul_pos (show 0 < ℓ by omega) I.n_pos
  omega

/-- **Theorem 2, part 1.** -/
theorem thm2_part1 (f : ProportionalityNotion) (hIL : IndependenceOfLosers f)
    (hMon : Monotonicity f) (hR : RobustnessToFullySatisfied f) (hLQ : LowerQuota f) :
    Refines f PJRPlus := by
  intro I W hW
  have hcomm := f.sel_committee I W hW
  refine ⟨hcomm, ?_⟩
  intro ℓ hℓ1 hℓk c hc N' hN' hL
  by_contra hlt
  push Not at hlt
  set S := I.groupWinners W N' with hSdef
  have hcC : c ∈ I.C := (Finset.mem_sdiff.mp hc).1
  have hcW : c ∉ W := (Finset.mem_sdiff.mp hc).2
  have hSW : S ⊆ W := by
    intro x hx
    simp only [hSdef, Instance.groupWinners, Finset.mem_biUnion, Finset.mem_inter] at hx
    obtain ⟨_, _, _, h⟩ := hx; exact h
  have hcS : c ∉ S := fun h => hcW (hSW h)
  have hWS : (W \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSW]
    have := hcomm.2; omega
  set C' := insert c W with hC'
  have hWC' : W ⊆ C' := Finset.subset_insert _ _
  have hC'C : C' ⊆ I.C := Finset.insert_subset hcC hcomm.1
  have hkC' : I.k ≤ C'.card := hcomm.2 ▸ Finset.card_le_card hWC'
  -- Step 1: restrict to C'
  set I1 := I.restrict C' hkC' with hI1
  have hW1 : W ∈ f I1 := IL_iter f hIL _ I W C' rfl hW hWC' hC'C hkC'
  -- Step 2: voters of N' approve insert c S
  let A2 : Fin I.n → Finset ℕ := fun i => if i ∈ N' then insert c S else I.A i ∩ C'
  have hA2 : ∀ i, A2 i ⊆ I1.C := by
    intro (i : Fin I.n)
    show A2 i ⊆ C'
    by_cases hi : i ∈ N'
    · simp only [A2, hi, if_true]
      exact Finset.insert_subset_insert _ hSW
    · simp only [A2, hi, if_false]; exact Finset.inter_subset_right
  have hW2 : W ∈ f (I1.withProfile A2 hA2) := by
    apply hMon I1 W hW1 A2 hA2
    intro (i : Fin I.n)
    show I.A i ∩ C' ⊆ A2 i ∧ A2 i \ (I.A i ∩ C') ⊆ W
    by_cases hi : i ∈ N'
    · simp only [A2, hi, if_true]
      have hci : c ∈ I.A i := by
        have := hN' hi
        simp only [Instance.supporters, Finset.mem_filter, Finset.mem_univ, true_and] at this
        exact this
      constructor
      · intro x hx
        rw [Finset.mem_inter, hC', Finset.mem_insert] at hx
        rcases hx with ⟨hxA, rfl | hxW⟩
        · exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          simp only [hSdef, Instance.groupWinners, Finset.mem_biUnion, Finset.mem_inter]
          exact ⟨i, hi, hxA, hxW⟩
      · intro x hx
        rw [Finset.mem_sdiff, Finset.mem_insert] at hx
        rcases hx with ⟨rfl | hxS, hx2⟩
        · exact absurd (Finset.mem_inter.mpr ⟨hci, Finset.mem_insert_self _ _⟩) hx2
        · exact hSW hxS
    · simp only [A2, hi, if_false]
      exact ⟨le_refl _, by simp⟩
  -- Step 3: other voters drop to (A ∩ W) \ S (robustness)
  set I2 := I1.withProfile A2 hA2 with hI2
  let A3 : Fin I.n → Finset ℕ := fun i => if i ∈ N' then insert c S else (A2 i ∩ W) \ S
  have hA3 : ∀ i, A3 i ⊆ I2.C := by
    intro (i : Fin I.n)
    show A3 i ⊆ C'
    by_cases hi : i ∈ N'
    · simp only [A3, hi, if_true]
      exact Finset.insert_subset_insert _ hSW
    · simp only [A3, hi, if_false]
      exact fun x hx => hWC' (Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1).2
  have hW3 : W ∈ f (I2.withProfile A3 hA3) := by
    apply hR I2 W hW2 A3 hA3
    intro (i : Fin I.n)
    by_cases hi : i ∈ N'
    · left; show A3 i = A2 i; simp only [A3, A2, hi, if_true]
    · right; show A3 i ⊆ A2 i ∩ W; simp only [A3, hi, if_false]; exact Finset.sdiff_subset
  -- Step 4: other voters approve W \ S (monotonicity)
  set I3 := I2.withProfile A3 hA3 with hI3
  let A4 : Fin I.n → Finset ℕ := fun i => if i ∈ N' then insert c S else W \ S
  have hA4 : ∀ i, A4 i ⊆ I3.C := by
    intro (i : Fin I.n)
    show A4 i ⊆ C'
    by_cases hi : i ∈ N'
    · simp only [A4, hi, if_true]
      exact Finset.insert_subset_insert _ hSW
    · simp only [A4, hi, if_false]
      exact fun x hx => hWC' (Finset.mem_sdiff.mp hx).1
  have hW4 : W ∈ f (I3.withProfile A4 hA4) := by
    apply hMon I3 W hW3 A4 hA4
    intro (i : Fin I.n)
    show A3 i ⊆ A4 i ∧ A4 i \ A3 i ⊆ W
    by_cases hi : i ∈ N'
    · simp only [A3, A4, hi, if_true]; exact ⟨le_refl _, by simp⟩
    · simp only [A3, A4, hi, if_false]
      refine ⟨?_, fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1⟩
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_inter] at hx
      exact Finset.mem_sdiff.mpr ⟨hx.1.2, hx.2⟩
  set I4 := I3.withProfile A4 hA4 with hI4
  -- I4 is a party-list instance
  have hne : insert c S ≠ W \ S := by
    intro h
    have : c ∈ W \ S := h ▸ Finset.mem_insert_self _ _
    exact hcW (Finset.mem_sdiff.mp this).1
  have hPL : I4.IsPartyList := by
    refine ⟨{insert c S, W \ S}, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.insert_nonempty _ _
      · exact hWS
    · have hd : Disjoint (insert c S) (W \ S) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_insert] at hx1
        rcases hx1 with rfl | hxS
        · exact hcW (Finset.mem_sdiff.mp hx2).1
        · exact (Finset.mem_sdiff.mp hx2).2 hxS
      intro p hp q hq hpq
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · exact hd
      · exact hd.symm
      · exact absurd rfl hpq
    · show _ = C'
      rw [Finset.biUnion_insert, Finset.singleton_biUnion]
      ext x
      simp only [id, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, hC']
      constructor
      · rintro ((rfl | hxS) | ⟨hxW, _⟩)
        · left; rfl
        · right; exact hSW hxS
        · right; exact hxW
      · rintro (rfl | hxW)
        · left; left; rfl
        · by_cases hxS : x ∈ S
          · left; right; exact hxS
          · right; exact ⟨hxW, hxS⟩
    · intro (i : Fin I.n)
      show A4 i ∈ _
      by_cases hi : i ∈ N'
      · simp only [A4, hi, if_true]; simp
      · simp only [A4, hi, if_false]; simp
  have hLQ4 := hLQ I4 hPL hW4
  obtain ⟨i0, hi0⟩ := nonempty_of_large I ℓ hℓ1 N' hL
  have hq := hLQ4.2 i0
  have hpv : I4.partyVoters i0 = N' := by
    apply Finset.ext
    intro (j : Fin I.n)
    rw [mem_partyVoters I4 i0 j]
    show A4 j = A4 i0 ↔ j ∈ N'
    by_cases hj : j ∈ N'
    · simp only [A4, hj, hi0, if_true]
    · simp only [A4, hj, hi0, if_true, if_false, iff_false]
      exact fun h => hne h.symm
  rw [hpv] at hq
  have hA40 : I4.A i0 = insert c S := by show A4 i0 = _; simp only [A4, hi0, if_true]
  rw [hA40] at hq
  have hWi : W ∩ insert c S = S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hxW, rfl | hxS⟩
      · exact absurd hxW hcW
      · exact hxS
    · intro hxS; exact ⟨hSW hxS, Or.inr hxS⟩
  rw [hWi, Finset.card_insert_of_notMem hcS] at hq
  have hq' : min (I.k * N'.card / I.n) (S.card + 1) ≤ S.card := hq
  have hdiv : ℓ ≤ I.k * N'.card / I.n := (Nat.le_div_iff_mul_le I.n_pos).mpr hL
  have := le_min hdiv (show ℓ ≤ S.card + 1 by omega)
  omega

/-- PJR+ satisfies the four axioms of Theorem 2. -/
theorem pjrPlus_IL : IndependenceOfLosers PJRPlus := by
  intro I W hW c0 hc0 h
  obtain ⟨hcomm, hP⟩ := hW
  have hc0W : c0 ∉ W := (Finset.mem_sdiff.mp hc0).2
  have hWC : W ⊆ I.C.erase c0 := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hx' => hc0W (hx' ▸ hx), hcomm.1 hx⟩
  refine ⟨⟨hWC, hcomm.2⟩, ?_⟩
  intro ℓ h1 h2 c hc N' hN' hL
  have hc' : c ∈ I.C \ W := by
    have := Finset.mem_sdiff.mp hc
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase this.1, this.2⟩
  have hN'' : N' ⊆ I.supporters c := by
    intro i hi
    have := (mem_supporters _ c i).mp (hN' hi)
    exact (mem_supporters I c i).mpr (Finset.mem_inter.mp this).1
  have key := hP ℓ h1 h2 c hc' N' hN'' hL
  have : (I.restrict (I.C.erase c0) h).groupWinners W N' = I.groupWinners W N' := by
    simp only [Instance.groupWinners, Instance.restrict]
    apply Finset.biUnion_congr rfl
    intro i _
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hWC]
  rw [this]; exact key

theorem pjrPlus_Mon : Monotonicity PJRPlus := by
  intro I W hW A' hA' hcond
  obtain ⟨hcomm, hP⟩ := hW
  refine ⟨hcomm, ?_⟩
  intro ℓ h1 h2 c hc N' hN' hL
  have hcW : c ∉ W := (Finset.mem_sdiff.mp hc).2
  have hN'' : N' ⊆ I.supporters c := by
    intro i hi
    have : c ∈ A' i := (mem_supporters _ c i).mp (hN' hi)
    apply (mem_supporters I c i).mpr
    by_contra hci
    exact hcW ((hcond i).2 (Finset.mem_sdiff.mpr ⟨this, hci⟩))
  have key := hP ℓ h1 h2 c hc N' hN'' hL
  refine key.trans (Finset.card_le_card ?_)
  simp only [Instance.groupWinners, Instance.withProfile]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ (le_refl _) |>.trans
    (Finset.biUnion_mono fun i _ => Finset.inter_subset_inter_right (hcond i).1)

theorem pjrPlus_R : RobustnessToFullySatisfied PJRPlus := by
  intro I W hW A' hA' hcond
  obtain ⟨hcomm, hP⟩ := hW
  refine ⟨hcomm, ?_⟩
  intro ℓ h1 h2 c hc N' hN' hL
  have hcW : c ∉ W := (Finset.mem_sdiff.mp hc).2
  have heq : ∀ i ∈ N', A' i = I.A i := by
    intro i hi
    have : c ∈ A' i := (mem_supporters _ c i).mp (hN' hi)
    rcases hcond i with h | h
    · exact h
    · exact absurd (Finset.mem_inter.mp (h this)).2 hcW
  have hN'' : N' ⊆ I.supporters c := by
    intro i hi
    have : c ∈ A' i := (mem_supporters _ c i).mp (hN' hi)
    apply (mem_supporters I c i).mpr
    rwa [heq i hi] at this
  have key := hP ℓ h1 h2 c hc N' hN'' hL
  have : (I.withProfile A' hA').groupWinners W N' = I.groupWinners W N' := by
    simp only [Instance.groupWinners, Instance.withProfile]
    exact Finset.biUnion_congr rfl fun i hi => by rw [heq i hi]
  rw [this]; exact key

theorem pjrPlus_LQ' : LowerQuota PJRPlus := by
  intro I hI W hW
  exact pjrPlus_LQ I hI W hW.1 hW.2

/-- prefixes of the sorted list of `S` -/
def pref (S : Finset ℕ) (m : ℕ) : Finset ℕ := ((S.sort (· ≤ ·)).take m).toFinset

theorem pref_subset (S : Finset ℕ) (m : ℕ) : pref S m ⊆ S := by
  intro x hx
  simp only [pref, List.mem_toFinset] at hx
  have := List.mem_of_mem_take hx
  simpa using this

theorem pref_mono (S : Finset ℕ) {a b : ℕ} (h : a ≤ b) : pref S a ⊆ pref S b := by
  intro x hx
  simp only [pref, List.mem_toFinset] at hx ⊢
  exact (List.take_prefix_take_left h).subset hx

theorem pref_card_le (S : Finset ℕ) (m : ℕ) : (pref S m).card ≤ m :=
  (List.toFinset_card_le _).trans (List.length_take_le _ _)

theorem pref_card (S : Finset ℕ) (m : ℕ) (h : m ≤ S.card) : (pref S m).card = m := by
  unfold pref
  rw [List.toFinset_card_of_nodup ((Finset.sort_nodup S _).sublist (List.take_sublist _ _)),
    List.length_take, Finset.length_sort]
  omega

/-- **Theorem 4, part 1.** -/
theorem thm4_part1 (f : ProportionalityNotion) (hIL : IndependenceOfLosers f)
    (hMon : Monotonicity f) (hR : RobustnessToFullySatisfied f)
    (hSw : IndependenceOfApprovalSwaps f) (hLQ : LowerQuota f) : Refines f EJRPlus := by
  intro I W hW
  have hcomm := f.sel_committee I W hW
  refine ⟨hcomm, ?_⟩
  intro ℓ hℓ1 hℓk c hc N' hN' hL
  have hcW : c ∉ W := (Finset.mem_sdiff.mp hc).2
  set S := I.groupWinners W N' with hSdef
  have hSW : S ⊆ W := by
    intro x hx
    simp only [hSdef, Instance.groupWinners, Finset.mem_biUnion, Finset.mem_inter] at hx
    obtain ⟨_, _, _, h⟩ := hx; exact h
  have hsubS : ∀ i ∈ N', I.A i ∩ W ⊆ S := by
    intro i hi x hx
    simp only [hSdef, Instance.groupWinners, Finset.mem_biUnion]
    exact ⟨i, hi, hx⟩
  let m : Fin I.n → ℕ := fun i => (I.A i ∩ W).card
  let A' : Fin I.n → Finset ℕ := fun i => if i ∈ N' then (I.A i \ W) ∪ pref S (m i) else I.A i
  have hA' : ∀ i, A' i ⊆ I.C := by
    intro i
    by_cases hi : i ∈ N'
    · simp only [A', hi, if_true]
      exact Finset.union_subset (Finset.sdiff_subset.trans (I.A_subset i))
        ((pref_subset S _).trans (hSW.trans hcomm.1))
    · simp only [A', hi, if_false]; exact I.A_subset i
  have hW' : W ∈ f (I.withProfile A' hA') := by
    apply hSw I W hW A' hA'
    intro i
    by_cases hi : i ∈ N'
    · simp only [A', hi, if_true]
      have hpW : pref S (m i) ⊆ W := (pref_subset S _).trans hSW
      constructor
      · ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h | h, hxW⟩
          · exact h
          · exact absurd (hpW h) hxW
        · rintro ⟨hxA, hxW⟩; exact ⟨Or.inl ⟨hxA, hxW⟩, hxW⟩
      · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hpW]
        have : (I.A i \ W) ∩ W = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
          tauto
        rw [this, Finset.empty_union, pref_card S (m i)
          (Finset.card_le_card (hsubS i hi))]
    · simp [A', hi]
  have hP := (thm2_part1 f hIL hMon hR hLQ _ hW').2
  have hN'' : N' ⊆ (I.withProfile A' hA').supporters c := by
    intro i hi
    have := (mem_supporters I c i).mp (hN' hi)
    refine (mem_supporters (I.withProfile A' hA') c i).mpr ?_
    show c ∈ A' i
    simp only [A', hi, if_true]
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨this, hcW⟩)
  have key := hP ℓ hℓ1 hℓk c hc N' hN'' hL
  obtain ⟨i0, hi0⟩ := nonempty_of_large I ℓ hℓ1 N' hL
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image N' m ⟨i0, hi0⟩
  refine ⟨j, hj, ?_⟩
  have hsub : (I.withProfile A' hA').groupWinners W N' ⊆ pref S (m j) := by
    intro x hx
    unfold Instance.groupWinners at hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    have hx' : x ∈ A' i ∩ W := hx
    have hAi : A' i = I.A i \ W ∪ pref S (m i) := if_pos hi
    rw [hAi] at hx'
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hx'
    rcases hx' with ⟨⟨_, hxW⟩ | hxp, hxW'⟩
    · exact absurd hxW' hxW
    · exact pref_mono S (hjmax i hi) hxp
  have := (Finset.card_le_card hsub).trans (pref_card_le S _)
  exact key.trans this

theorem ejrPlus_IL : IndependenceOfLosers EJRPlus := by
  intro I W hW c0 hc0 h
  obtain ⟨hcomm, hP⟩ := hW
  have hc0W : c0 ∉ W := (Finset.mem_sdiff.mp hc0).2
  have hWC : W ⊆ I.C.erase c0 := fun x hx =>
    Finset.mem_erase.mpr ⟨fun hx' => hc0W (hx' ▸ hx), hcomm.1 hx⟩
  refine ⟨⟨hWC, hcomm.2⟩, ?_⟩
  intro ℓ h1 h2 c hc N' hN' hL
  have hc' : c ∈ I.C \ W := by
    have := Finset.mem_sdiff.mp hc
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase this.1, this.2⟩
  have hN'' : N' ⊆ I.supporters c := by
    intro i hi
    have := (mem_supporters _ c i).mp (hN' hi)
    exact (mem_supporters I c i).mpr (Finset.mem_inter.mp this).1
  obtain ⟨i, hi, hiW⟩ := hP ℓ h1 h2 c hc' N' hN'' hL
  refine ⟨i, hi, ?_⟩
  show ℓ ≤ (I.A i ∩ I.C.erase c0 ∩ W).card
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hWC]; exact hiW

theorem ejrPlus_Mon : Monotonicity EJRPlus := by
  intro I W hW A' hA' hcond
  obtain ⟨hcomm, hP⟩ := hW
  refine ⟨hcomm, ?_⟩
  intro ℓ h1 h2 c hc N' hN' hL
  have hcW : c ∉ W := (Finset.mem_sdiff.mp hc).2
  have hN'' : N' ⊆ I.supporters c := by
    intro i hi
    have : c ∈ A' i := (mem_supporters _ c i).mp (hN' hi)
    apply (mem_supporters I c i).mpr
    by_contra hci
    exact hcW ((hcond i).2 (Finset.mem_sdiff.mpr ⟨this, hci⟩))
  obtain ⟨i, hi, hiW⟩ := hP ℓ h1 h2 c hc N' hN'' hL
  exact ⟨i, hi, hiW.trans (Finset.card_le_card (Finset.inter_subset_inter_right (hcond i).1))⟩

theorem ejrPlus_R : RobustnessToFullySatisfied EJRPlus := by
  intro I W hW A' hA' hcond
  obtain ⟨hcomm, hP⟩ := hW
  refine ⟨hcomm, ?_⟩
  intro ℓ h1 h2 c hc N' hN' hL
  have hcW : c ∉ W := (Finset.mem_sdiff.mp hc).2
  have heq : ∀ i ∈ N', A' i = I.A i := by
    intro i hi
    have : c ∈ A' i := (mem_supporters _ c i).mp (hN' hi)
    rcases hcond i with h | h
    · exact h
    · exact absurd (Finset.mem_inter.mp (h this)).2 hcW
  have hN'' : N' ⊆ I.supporters c := by
    intro i hi
    have : c ∈ A' i := (mem_supporters _ c i).mp (hN' hi)
    apply (mem_supporters I c i).mpr
    rwa [heq i hi] at this
  obtain ⟨i, hi, hiW⟩ := hP ℓ h1 h2 c hc N' hN'' hL
  refine ⟨i, hi, ?_⟩
  show ℓ ≤ (A' i ∩ W).card
  rw [heq i hi]; exact hiW

theorem ejrPlus_Sw : IndependenceOfApprovalSwaps EJRPlus := by
  intro I W hW A' hA' hcond
  obtain ⟨hcomm, hP⟩ := hW
  refine ⟨hcomm, ?_⟩
  intro ℓ h1 h2 c hc N' hN' hL
  have hcW : c ∉ W := (Finset.mem_sdiff.mp hc).2
  have hN'' : N' ⊆ I.supporters c := by
    intro i hi
    have : c ∈ A' i := (mem_supporters _ c i).mp (hN' hi)
    apply (mem_supporters I c i).mpr
    have h3 : c ∈ A' i \ W := Finset.mem_sdiff.mpr ⟨this, hcW⟩
    rw [(hcond i).1] at h3
    exact (Finset.mem_sdiff.mp h3).1
  obtain ⟨i, hi, hiW⟩ := hP ℓ h1 h2 c hc N' hN'' hL
  refine ⟨i, hi, ?_⟩
  show ℓ ≤ (A' i ∩ W).card
  rw [(hcond i).2]; exact hiW

theorem ejrPlus_LQ : LowerQuota EJRPlus := by
  intro I hI W hW
  exact pjrPlus_LQ I hI W hW.1 (pjrPlus_of_ejrPlus I W hW.2)

end AP_T2

theorem solution :
    (∀ f : ProportionalityNotion, IndependenceOfLosers f → Monotonicity f →
        RobustnessToFullySatisfied f → IndependenceOfApprovalSwaps f → LowerQuota f →
          Refines f EJRPlus) ∧
      (IndependenceOfLosers EJRPlus ∧ Monotonicity EJRPlus ∧ RobustnessToFullySatisfied EJRPlus ∧
        IndependenceOfApprovalSwaps EJRPlus ∧ LowerQuota EJRPlus) :=
  ⟨AP_T2.thm4_part1, AP_T2.ejrPlus_IL, AP_T2.ejrPlus_Mon, AP_T2.ejrPlus_R, AP_T2.ejrPlus_Sw,
    AP_T2.ejrPlus_LQ⟩
