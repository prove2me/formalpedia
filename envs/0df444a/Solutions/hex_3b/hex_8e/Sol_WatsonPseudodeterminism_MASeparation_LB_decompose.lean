-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.decompose
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:29:18.491241+00:00
-- url     : https://prove2.me/submissions/467cfbdb-e13f-4b50-a1e0-31aa56256361

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB
import Theorems.hex_1c.hex_5d.Thm_WatsonPseudodeterminism_MASeparation_LB_packing_rel

open WatsonPseudodeterminism.MASeparation
open WatsonPseudodeterminism.MASeparation.LB

namespace PROTAux

theorem mem_rectPoints {X Y : Type} (R : Rectangle X Y) (p : X × Y) :
    p ∈ rectPoints R ↔ p.1 ∈ R.1 ∧ p.2 ∈ R.2 := by
  unfold rectPoints; simp [Finset.mem_product]

theorem protocol_rectangles_aux {X Y : Type} (P : Protocol X Y) (b : Bool) :
    ∀ R : Rectangle X Y, ∃ L : List (Rectangle X Y), L.length ≤ 2 ^ P.depth ∧
      (∀ Q ∈ L, Subrectangle Q R) ∧
      (∀ Q ∈ L, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = b) ∧
      L.Pairwise DisjointRectangles ∧
      (∀ p ∈ rectPoints R, P.eval p.1 p.2 = b → ∃ Q ∈ L, p ∈ rectPoints Q) := by
  induction P with
  | leaf b' =>
    intro R
    by_cases hb : b' = b
    · refine ⟨[R], by simp [Protocol.depth], ?_, ?_, by simp, ?_⟩
      · intro Q hQ; simp at hQ; subst hQ; exact fun _ h => h
      · intro Q _ p _; simp [Protocol.eval, hb]
      · intro p hp _; exact ⟨R, by simp, hp⟩
    · refine ⟨[], by simp, by simp, by simp, by simp, ?_⟩
      intro p _ hp; simp [Protocol.eval] at hp; exact absurd hp hb
  | alice bit p q ihp ihq =>
    intro R
    obtain ⟨L0, h0l, h0s, h0e, h0p, h0c⟩ := ihp (R.1.filter (fun x => bit x = false), R.2)
    obtain ⟨L1, h1l, h1s, h1e, h1p, h1c⟩ := ihq (R.1.filter (fun x => bit x = true), R.2)
    refine ⟨L0 ++ L1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, Protocol.depth]
      have a : 2 ^ p.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have c : 2 ^ q.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      rw [pow_add]; omega
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have := h0s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨(Finset.mem_filter.1 this.1).1, this.2⟩
      · have := h1s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨(Finset.mem_filter.1 this.1).1, this.2⟩
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have hs := h0s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.1).2
        simp only [Protocol.eval, hb]; exact h0e Q h x hx
      · have hs := h1s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.1).2
        simp only [Protocol.eval, hb]; exact h1e Q h x hx
    · rw [List.pairwise_append]
      refine ⟨h0p, h1p, ?_⟩
      intro Q hQ Q' hQ'
      unfold DisjointRectangles
      rw [Finset.disjoint_left]
      intro x hx hx'
      have a := h0s Q hQ hx; have c := h1s Q' hQ' hx'
      rw [mem_rectPoints] at a c
      have := (Finset.mem_filter.1 a.1).2; have := (Finset.mem_filter.1 c.1).2
      simp_all
    · intro x hx he
      rw [mem_rectPoints] at hx
      cases hb : bit x.1
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_left _ hQ, hxQ⟩) :
          (∃ Q ∈ L0, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h0c
        · rw [mem_rectPoints]; exact ⟨Finset.mem_filter.2 ⟨hx.1, hb⟩, hx.2⟩
        · simpa [Protocol.eval, hb] using he
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_right _ hQ, hxQ⟩) :
          (∃ Q ∈ L1, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h1c
        · rw [mem_rectPoints]; exact ⟨Finset.mem_filter.2 ⟨hx.1, hb⟩, hx.2⟩
        · simpa [Protocol.eval, hb] using he
  | bob bit p q ihp ihq =>
    intro R
    obtain ⟨L0, h0l, h0s, h0e, h0p, h0c⟩ := ihp (R.1, R.2.filter (fun y => bit y = false))
    obtain ⟨L1, h1l, h1s, h1e, h1p, h1c⟩ := ihq (R.1, R.2.filter (fun y => bit y = true))
    refine ⟨L0 ++ L1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, Protocol.depth]
      have a : 2 ^ p.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have c : 2 ^ q.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      rw [pow_add]; omega
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have := h0s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨this.1, (Finset.mem_filter.1 this.2).1⟩
      · have := h1s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨this.1, (Finset.mem_filter.1 this.2).1⟩
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have hs := h0s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.2).2
        simp only [Protocol.eval, hb]; exact h0e Q h x hx
      · have hs := h1s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.2).2
        simp only [Protocol.eval, hb]; exact h1e Q h x hx
    · rw [List.pairwise_append]
      refine ⟨h0p, h1p, ?_⟩
      intro Q hQ Q' hQ'
      unfold DisjointRectangles
      rw [Finset.disjoint_left]
      intro x hx hx'
      have a := h0s Q hQ hx; have c := h1s Q' hQ' hx'
      rw [mem_rectPoints] at a c
      have := (Finset.mem_filter.1 a.2).2; have := (Finset.mem_filter.1 c.2).2
      simp_all
    · intro x hx he
      rw [mem_rectPoints] at hx
      cases hb : bit x.2
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_left _ hQ, hxQ⟩) :
          (∃ Q ∈ L0, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h0c
        · rw [mem_rectPoints]; exact ⟨hx.1, Finset.mem_filter.2 ⟨hx.2, hb⟩⟩
        · simpa [Protocol.eval, hb] using he
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_right _ hQ, hxQ⟩) :
          (∃ Q ∈ L1, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h1c
        · rw [mem_rectPoints]; exact ⟨hx.1, Finset.mem_filter.2 ⟨hx.2, hb⟩⟩
        · simpa [Protocol.eval, hb] using he


open Classical in
theorem decomp_aux (n : ℕ) (hn : 2 ^ 10 ≤ n) (s : GadgetStructure (gadgetLength n) n)
    (R : GadgetRectangle (gadgetLength n) n) (hR : Subrectangle R s.rectangle)
    (z : Fin n → Bool) (hz : s.Agrees z) (k : ℝ)
    (hk : (2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ) ≤ ((slice R z).card : ℝ))
    (P : Protocol (BlockInput (gadgetLength n) n) (BlockInput (gadgetLength n) n))
    (D e : ℕ) (hP : P.depth ≤ D) (b : Bool) :
    ∃ qs : Finset (GadgetRectangle (gadgetLength n) n),
      (∀ Q ∈ qs, Subrectangle Q R) ∧
      (∀ Q ∈ qs, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = b) ∧
      (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
      (0.99 : ℝ) * ((((slice R z).filter (fun p => P.eval p.1 p.2 = b)).card : ℝ) -
          (2 : ℝ) ^ (-((e : ℝ) + 4)) * ((slice R z).card : ℝ)) ≤ ∑ Q ∈ qs, ((slice Q z).card : ℝ) ∧
      ∀ Q ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) n, Extends s s' ∧ s'.Agrees z ∧
        StructureBalanced Q s' ∧
        (s'.width : ℝ) - s.width ≤ k + D + e + 12 ∧
        (2 : ℝ) ^ (-(k + D + e + 12 - ((s'.width : ℝ) - s.width))) *
            ((slice s'.rectangle z).card : ℝ) ≤ ((slice Q z).card : ℝ) := by
  obtain ⟨L, hLl, hLs, hLe, hLp, hLc⟩ := PROTAux.protocol_rectangles_aux P b R
  set w : GadgetRectangle (gadgetLength n) n → ℝ := fun Q => ((slice Q z).card : ℝ) with hw
  set thr : ℝ := (2 : ℝ) ^ (-((D : ℝ) + e + 4)) * w R with hthr
  have mem_slice : ∀ (Q : GadgetRectangle (gadgetLength n) n) p,
      p ∈ slice Q z ↔ p ∈ rectPoints Q ∧ gadgetPower p.1 p.2 = z := by
    intro Q p; unfold slice; simp
  have sub_trans : ∀ (A B C : GadgetRectangle (gadgetLength n) n),
      Subrectangle A B → Subrectangle B C → Subrectangle A C := fun A B C h1 h2 => h1.trans h2
  -- packing for every major rectangle
  have hpk : ∀ Q ∈ L, thr ≤ w Q → ∃ qs : Finset (GadgetRectangle (gadgetLength n) n),
      (∀ Q' ∈ qs, Subrectangle Q' Q) ∧
      (∀ Q' ∈ qs, ∀ Q'' ∈ qs, Q' ≠ Q'' → DisjointRectangles Q' Q'') ∧
      (0.99 : ℝ) * w Q ≤ ∑ Q' ∈ qs, w Q' ∧
      ∀ Q' ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) n, Extends s s' ∧
        ((s'.width : ℝ) - s.width ≤ (k + D + e + 4) + 8) ∧ s'.Agrees z ∧ StructureBalanced Q' s' ∧
        (2 : ℝ) ^ (-((k + D + e + 4) + 8 - ((s'.width : ℝ) - s.width))) *
          ((slice s'.rectangle z).card : ℝ) ≤ w Q' := by
    intro Q hQ hmaj
    apply packing_rel n n hn le_rfl s Q (sub_trans _ _ _ (hLs Q hQ) hR) z hz (k + D + e + 4)
    have e1 : (2 : ℝ) ^ (-(k + D + e + 4)) = (2 : ℝ) ^ (-((D : ℝ) + e + 4)) * (2 : ℝ) ^ (-k) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [e1, mul_assoc]
    calc (2 : ℝ) ^ (-((D : ℝ) + e + 4)) * ((2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ))
        ≤ (2 : ℝ) ^ (-((D : ℝ) + e + 4)) * w R := by gcongr
      _ ≤ w Q := hmaj
  choose! f hf using hpk
  set M : Finset (GadgetRectangle (gadgetLength n) n) := L.toFinset.filter (fun Q => thr ≤ w Q) with hM
  set f' : GadgetRectangle (gadgetLength n) n → Finset (GadgetRectangle (gadgetLength n) n) :=
    fun Q => (f Q).filter (fun Q' => (rectPoints Q').Nonempty) with hf'
  have hMmem : ∀ Q ∈ M, Q ∈ L ∧ thr ≤ w Q := by
    intro Q hQ; rw [hM, Finset.mem_filter, List.mem_toFinset] at hQ; exact hQ
  have hdisjL : ∀ Q₁ ∈ L, ∀ Q₂ ∈ L, Q₁ ≠ Q₂ → DisjointRectangles Q₁ Q₂ :=
    haveI : Std.Symm (DisjointRectangles (X := BlockInput (gadgetLength n) n)
      (Y := BlockInput (gadgetLength n) n)) := ⟨fun a b h => Disjoint.symm h⟩
    hLp.forall
  refine ⟨M.biUnion f', ?_, ?_, ?_, ?_, ?_⟩
  · intro Q' hQ'
    obtain ⟨Q, hQM, hQ'f⟩ := Finset.mem_biUnion.1 hQ'
    have ⟨hQL, hmaj⟩ := hMmem Q hQM
    exact sub_trans _ _ _ ((hf Q hQL hmaj).1 Q' (Finset.mem_filter.1 hQ'f).1) (hLs Q hQL)
  · intro Q' hQ' p hp
    obtain ⟨Q, hQM, hQ'f⟩ := Finset.mem_biUnion.1 hQ'
    have ⟨hQL, hmaj⟩ := hMmem Q hQM
    exact hLe Q hQL p ((hf Q hQL hmaj).1 Q' (Finset.mem_filter.1 hQ'f).1 hp)
  · intro Q₁' h1 Q₂' h2 hne
    obtain ⟨Q₁, hQ1M, hQ1f⟩ := Finset.mem_biUnion.1 h1
    obtain ⟨Q₂, hQ2M, hQ2f⟩ := Finset.mem_biUnion.1 h2
    have ⟨hQ1L, hmaj1⟩ := hMmem Q₁ hQ1M
    have ⟨hQ2L, hmaj2⟩ := hMmem Q₂ hQ2M
    by_cases hQ : Q₁ = Q₂
    · subst hQ
      exact (hf Q₁ hQ1L hmaj1).2.1 Q₁' (Finset.mem_filter.1 hQ1f).1 Q₂' (Finset.mem_filter.1 hQ2f).1 hne
    · have hd := hdisjL Q₁ hQ1L Q₂ hQ2L hQ
      unfold DisjointRectangles at hd ⊢
      exact Disjoint.mono ((hf Q₁ hQ1L hmaj1).1 Q₁' (Finset.mem_filter.1 hQ1f).1)
        ((hf Q₂ hQ2L hmaj2).1 Q₂' (Finset.mem_filter.1 hQ2f).1) hd
  · -- the mass bound
    have hpd : (↑M : Set _).PairwiseDisjoint f' := by
      intro Q₁ h1 Q₂ h2 hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Q' a1 a2
      have ⟨hQ1L, hmaj1⟩ := hMmem Q₁ h1
      have ⟨hQ2L, hmaj2⟩ := hMmem Q₂ h2
      have s1 := (hf Q₁ hQ1L hmaj1).1 Q' (Finset.mem_filter.1 a1).1
      have s2 := (hf Q₂ hQ2L hmaj2).1 Q' (Finset.mem_filter.1 a2).1
      obtain ⟨p, hp⟩ := (Finset.mem_filter.1 a1).2
      have hd := hdisjL Q₁ hQ1L Q₂ hQ2L hne
      unfold DisjointRectangles at hd
      exact Finset.disjoint_left.1 hd (s1 hp) (s2 hp)
    rw [Finset.sum_biUnion hpd]
    have hff : ∀ Q, ∑ Q' ∈ f' Q, w Q' = ∑ Q' ∈ f Q, w Q' := by
      intro Q
      rw [hf', Finset.sum_filter_of_ne]
      intro Q' _ hw0
      by_contra hne
      apply hw0
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : slice Q' z = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        have := ((mem_slice Q' p).1 hp).1; rw [hne] at this; simp at this
      simp [hw, this]
    rw [Finset.sum_congr rfl (fun Q _ => hff Q)]
    -- cover bound
    have hcover : (((slice R z).filter (fun p => P.eval p.1 p.2 = b)).card : ℝ) ≤
        ∑ Q ∈ L.toFinset, w Q := by
      have hsub : (slice R z).filter (fun p => P.eval p.1 p.2 = b) ⊆
          L.toFinset.biUnion (fun Q => slice Q z) := by
        intro p hp
        rw [Finset.mem_filter, mem_slice] at hp
        obtain ⟨Q, hQ, hpQ⟩ := hLc p hp.1.1 hp.2
        exact Finset.mem_biUnion.2 ⟨Q, List.mem_toFinset.2 hQ, (mem_slice Q p).2 ⟨hpQ, hp.1.2⟩⟩
      have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      simp only [hw]; exact_mod_cast this
    have hsplit := Finset.sum_filter_add_sum_filter_not L.toFinset (fun Q => thr ≤ w Q) w
    have hminor : ∑ Q ∈ L.toFinset.filter (fun Q => ¬ thr ≤ w Q), w Q ≤
        (2 : ℝ) ^ (-((e : ℝ) + 4)) * w R := by
      calc ∑ Q ∈ L.toFinset.filter (fun Q => ¬ thr ≤ w Q), w Q
          ≤ ∑ _Q ∈ L.toFinset.filter (fun Q => ¬ thr ≤ w Q), thr := by
            apply Finset.sum_le_sum; intro Q hQ; exact (not_le.1 (Finset.mem_filter.1 hQ).2).le
        _ = (L.toFinset.filter (fun Q => ¬ thr ≤ w Q)).card * thr := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ D * thr := by
            have hthr0 : 0 ≤ thr := by rw [hthr]; positivity
            gcongr
            have h1 := Finset.card_filter_le L.toFinset (fun Q => ¬ thr ≤ w Q)
            have h2 := List.toFinset_card_le L
            have h3 : 2 ^ P.depth ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hP
            exact_mod_cast (h1.trans h2).trans (hLl.trans h3)
        _ = (2 : ℝ) ^ (-((e : ℝ) + 4)) * w R := by
            rw [hthr, ← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
            congr 2; ring
    have hmaj : (0.99 : ℝ) * ∑ Q ∈ M, w Q ≤ ∑ Q ∈ M, ∑ Q' ∈ f Q, w Q' := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro Q hQ
      have ⟨hQL, hmj⟩ := hMmem Q hQ
      exact (hf Q hQL hmj).2.2.1
    have : ((((slice R z).filter (fun p => P.eval p.1 p.2 = b)).card : ℝ) -
        (2 : ℝ) ^ (-((e : ℝ) + 4)) * w R) ≤ ∑ Q ∈ M, w Q := by
      rw [hM]; linarith
    calc (0.99 : ℝ) * ((((slice R z).filter (fun p => P.eval p.1 p.2 = b)).card : ℝ) -
          (2 : ℝ) ^ (-((e : ℝ) + 4)) * ((slice R z).card : ℝ))
        ≤ (0.99 : ℝ) * ∑ Q ∈ M, w Q := by gcongr
      _ ≤ _ := hmaj
  · intro Q' hQ'
    obtain ⟨Q, hQM, hQ'f⟩ := Finset.mem_biUnion.1 hQ'
    have ⟨hQL, hmaj⟩ := hMmem Q hQM
    obtain ⟨s', h1, h2, h3, h4, h5⟩ := (hf Q hQL hmaj).2.2.2 Q' (Finset.mem_filter.1 hQ'f).1
    refine ⟨s', h1, h3, h4, by linarith, ?_⟩
    have e2 : -(k + D + e + 12 - ((s'.width : ℝ) - s.width)) =
        -((k + D + e + 4) + 8 - ((s'.width : ℝ) - s.width)) := by ring
    rw [e2]; exact h5

end PROTAux

theorem solution (n : ℕ) (hn : 2 ^ 10 ≤ n) (s : GadgetStructure (gadgetLength n) n)
    (R : GadgetRectangle (gadgetLength n) n) (hR : Subrectangle R s.rectangle)
    (z : Fin n → Bool) (hz : s.Agrees z) (k : ℝ)
    (hk : (2 : ℝ) ^ (-k) * ((slice s.rectangle z).card : ℝ) ≤ ((slice R z).card : ℝ))
    (P : Protocol (BlockInput (gadgetLength n) n) (BlockInput (gadgetLength n) n))
    (D e : ℕ) (hP : P.depth ≤ D) (b : Bool) :
    ∃ qs : Finset (GadgetRectangle (gadgetLength n) n),
      (∀ Q ∈ qs, Subrectangle Q R) ∧
      (∀ Q ∈ qs, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = b) ∧
      (∀ Q ∈ qs, ∀ Q' ∈ qs, Q ≠ Q' → DisjointRectangles Q Q') ∧
      (0.99 : ℝ) * ((((slice R z).filter (fun p => P.eval p.1 p.2 = b)).card : ℝ) -
          (2 : ℝ) ^ (-((e : ℝ) + 4)) * ((slice R z).card : ℝ)) ≤ ∑ Q ∈ qs, ((slice Q z).card : ℝ) ∧
      ∀ Q ∈ qs, ∃ s' : GadgetStructure (gadgetLength n) n, Extends s s' ∧ s'.Agrees z ∧
        StructureBalanced Q s' ∧
        (s'.width : ℝ) - s.width ≤ k + D + e + 12 ∧
        (2 : ℝ) ^ (-(k + D + e + 12 - ((s'.width : ℝ) - s.width))) *
            ((slice s'.rectangle z).card : ℝ) ≤ ((slice Q z).card : ℝ) :=
  PROTAux.decomp_aux n hn s R hR z hz k hk P D e hP b
