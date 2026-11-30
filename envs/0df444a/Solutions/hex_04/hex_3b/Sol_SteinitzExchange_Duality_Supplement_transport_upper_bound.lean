-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.transport_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:16.185893+00:00
-- url     : https://prove2.me/submissions/985af3be-c74b-4675-910d-69e7a38e2d97

import Mathlib
import Definitions.hex_07.hex_19.Def_SteinitzExchange_Duality_IntegralBaseSet
import Definitions.hex_66.hex_ca.Def_SteinitzExchange_Duality_Exchange
import Definitions.hex_f2.hex_b7.Def_SteinitzExchange_Duality_Supplement_Transportation

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement

/-- Theorem 2.3, p. 281, with the finite attained maximum asserted immediately
above it. This is the real transportation problem printed in (2.8). -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (B : Finset (V → ℤ)) (hB : IsIntegralBaseSet B) (ω : (V → ℤ) → ℝ)
    (hω : SatisfiesEXC B ω) (x y : V → ℤ) (hx : x ∈ B) (hy : y ∈ B) :
    (∃ shipment : transportArcs B x y → ℝ, IsTransport B x y shipment ∧
      transportBound B ω x y = (transportValue B ω x y shipment : EReal)) ∧
    (ω y : EReal) ≤ (ω x : EReal) + transportBound B ω x y := by
      classical
      have hmem : ∀ (y' : V → ℤ) (a : V × V), a ∈ transportArcs B x y' ↔
          (y' a.1 < x a.1 ∧ x a.2 < y' a.2 ∧ x - chi a.1 + chi a.2 ∈ B) := by
        intro y' a
        unfold transportArcs
        simp
      have hchi : ∀ (u w : V), chi u w = if w = u then 1 else 0 := by
        intro u w; simp [chi, Pi.single_apply]
      have hbase : ∀ y' ∈ B, (∀ w, y' w ≤ x w) → y' = x := by
        intro y' hy' hle
        by_contra hne
        obtain ⟨u, hu⟩ : ∃ u, y' u ≠ x u := by
          by_contra h; push Not at h; exact hne (funext h)
        have hlt : 0 < (x - y') u := by
          simp only [Pi.sub_apply]; have := hle u; omega
        obtain ⟨v, hv, -⟩ := hB.2 x hx y' hy' u hlt
        simp only [Pi.sub_apply] at hv
        have := hle v; omega
      have hzero : ∃ f : V × V → ℝ, (∀ a, 0 ≤ f a) ∧ (∀ a, f a ≠ 0 → a ∈ transportArcs B x x) ∧
            (∀ u, ∑ w, f (u, w) = ((max (x u - x u) 0 : ℤ) : ℝ)) ∧
            (∀ w, ∑ u, f (u, w) = ((max (x w - x w) 0 : ℤ) : ℝ)) ∧
            ω x - ω x ≤ ∑ a, (ω (x - chi a.1 + chi a.2) - ω x) * f a := by
        refine ⟨0, fun _ => le_refl _, fun a h => absurd rfl h, ?_, ?_, ?_⟩
        · intro u; simp
        · intro w; simp
        · simp
      have hclaim : ∀ n : ℕ, ∀ y' ∈ B, (∑ w, (y' w - x w).toNat) ≤ n →
          ∃ f : V × V → ℝ, (∀ a, 0 ≤ f a) ∧ (∀ a, f a ≠ 0 → a ∈ transportArcs B x y') ∧
            (∀ u, ∑ w, f (u, w) = ((max (x u - y' u) 0 : ℤ) : ℝ)) ∧
            (∀ w, ∑ u, f (u, w) = ((max (y' w - x w) 0 : ℤ) : ℝ)) ∧
            ω y' - ω x ≤ ∑ a, (ω (x - chi a.1 + chi a.2) - ω x) * f a := by
        intro n
        induction n with
        | zero =>
          intro y' hy' hsum
          have hle : ∀ w, y' w ≤ x w := by
            intro w
            have h0 : (y' w - x w).toNat = 0 := by
              have := Finset.single_le_sum (f := fun w => (y' w - x w).toNat)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
              omega
            omega
          rw [hbase y' hy' hle]; exact hzero
        | succ n ih =>
          intro y' hy' hsum
          by_cases hex : ∃ v, x v < y' v
          · obtain ⟨v, hv⟩ := hex
            have hv' : 0 < (y' - x) v := by simp only [Pi.sub_apply]; omega
            obtain ⟨u, hu, hy1, hx1, hω1⟩ := hω y' hy' x hx v hv'
            simp only [Pi.sub_apply] at hu
            have huv : u ≠ v := by rintro rfl; omega
            have hxeq : x + chi v - chi u = x - chi u + chi v := by abel
            rw [hxeq] at hx1 hω1
            set y'' := y' - chi v + chi u with hy''
            have hy''u : y'' u = y' u + 1 := by simp [y'', hchi, huv]
            have hy''v : y'' v = y' v - 1 := by simp [y'', hchi, huv.symm]
            have hy''o : ∀ w, w ≠ u → w ≠ v → y'' w = y' w := by
              intro w h1 h2; simp [y'', hchi, h1, h2]
            have hcase : ∀ w, (w = u ∧ y'' w = y' w + 1) ∨ (w = v ∧ y'' w = y' w - 1) ∨
                (w ≠ u ∧ w ≠ v ∧ y'' w = y' w) := by
              intro w
              by_cases h1 : w = u
              · left; subst h1; exact ⟨rfl, hy''u⟩
              · by_cases h2 : w = v
                · right; left; subst h2; exact ⟨rfl, hy''v⟩
                · right; right; exact ⟨h1, h2, hy''o w h1 h2⟩
            have K1 : ∀ w, y'' w < x w → y' w < x w := by
              intro w h
              rcases hcase w with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨-, -, h'⟩ <;> omega
            have K2 : ∀ w, x w < y'' w → x w < y' w := by
              intro w h
              rcases hcase w with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨-, -, h'⟩ <;> omega
            have K3 : ∀ w, (max (x w - y'' w) 0 : ℤ) + (if w = u then 1 else 0) =
                max (x w - y' w) 0 := by
              intro w
              by_cases hwu : w = u
              · subst hwu; rw [if_pos rfl, hy''u]; omega
              · rw [if_neg hwu]
                by_cases hwv : w = v
                · subst hwv; rw [hy''v]; omega
                · rw [hy''o w hwu hwv]; simp
            have K4 : ∀ w, (max (y'' w - x w) 0 : ℤ) + (if w = v then 1 else 0) =
                max (y' w - x w) 0 := by
              intro w
              by_cases hwv : w = v
              · subst hwv; rw [if_pos rfl, hy''v]; omega
              · rw [if_neg hwv]
                by_cases hwu : w = u
                · subst hwu; rw [hy''u]; omega
                · rw [hy''o w hwu hwv]; simp
            have hsum' : (∑ w, (y'' w - x w).toNat) ≤ n := by
              have hlt : (∑ w, (y'' w - x w).toNat) < ∑ w, (y' w - x w).toNat := by
                apply Finset.sum_lt_sum
                · intro w _
                  rcases hcase w with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨-, -, h'⟩ <;> omega
                · exact ⟨v, Finset.mem_univ _, by rw [hy''v]; omega⟩
              omega
            obtain ⟨f, hf0, hfsupp, hfrow, hfcol, hfval⟩ := ih y'' hy1 hsum'
            refine ⟨fun a => f a + if a = (u, v) then 1 else 0, ?_, ?_, ?_, ?_, ?_⟩
            · intro a; have := hf0 a; dsimp only; split_ifs <;> linarith
            · intro a ha
              rw [hmem]
              by_cases hauv : a = (u, v)
              · subst hauv; exact ⟨by simp only; omega, hv, hx1⟩
              · have hfa : f a ≠ 0 := by simpa [hauv] using ha
                obtain ⟨h1, h2, h3⟩ := (hmem y'' a).1 (hfsupp a hfa)
                exact ⟨K1 _ h1, K2 _ h2, h3⟩
            · intro u0
              rw [← K3 u0, Int.cast_add, ← hfrow u0, Finset.sum_add_distrib]
              congr 1
              by_cases h : u0 = u
              · subst h; simp
              · simp [h]
            · intro w0
              rw [← K4 w0, Int.cast_add, ← hfcol w0, Finset.sum_add_distrib]
              congr 1
              by_cases h : w0 = v
              · subst h; simp
              · simp [h]
            · have : ∑ a, (ω (x - chi a.1 + chi a.2) - ω x) * (f a + if a = (u, v) then 1 else 0)
                  = ∑ a, (ω (x - chi a.1 + chi a.2) - ω x) * f a + (ω (x - chi u + chi v) - ω x) := by
                simp [mul_add, Finset.sum_add_distrib]
              rw [this]
              linarith
          · push Not at hex
            rw [hbase y' hy' hex]; exact hzero

      obtain ⟨f, hf0, hfs, hfr, hfc, hfv⟩ := hclaim _ y hy le_rfl
      have hconv : ∀ g : V × V → ℝ, (∀ a, f a = 0 → g a = 0) →
          ∑ a : transportArcs B x y, g a.1 = ∑ a, g a := by
        intro g hg
        rw [Finset.sum_coe_sort]
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        apply hg
        by_contra h
        exact ha (hfs a h)
      set s0 : transportArcs B x y → ℝ := fun a => f a.1 with hs0def
      have hs0 : IsTransport B x y s0 := by
        refine ⟨fun a => hf0 a.1, ?_, ?_⟩
        · intro u hu
          rw [hconv (fun a => if a.1 = u then f a else 0) (by intro a h; simp [h])]
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
          rw [Finset.sum_congr rfl (fun w _ => if_pos rfl), hfr u, max_eq_left (by omega)]
        · intro v hv
          rw [hconv (fun a => if a.2 = v then f a else 0) (by intro a h; simp [h])]
          rw [Fintype.sum_prod_type_right]
          rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (by simp)]
          rw [Finset.sum_congr rfl (fun w _ => if_pos rfl), hfc v, max_eq_left (by omega)]
      have hval0 : transportValue B ω x y s0 = ∑ a, (ω (x - chi a.1 + chi a.2) - ω x) * f a := by
        unfold transportValue
        exact hconv (fun a => (ω (x - chi a.1 + chi a.2) - ω x) * f a) (by intro a h; simp [h])
      set K : Set (transportArcs B x y → ℝ) := {s | IsTransport B x y s} with hKdef
      have hKsub : K ⊆ Set.pi Set.univ
          (fun a : transportArcs B x y => Set.Icc (0 : ℝ) ((x a.1.1 - y a.1.1 : ℤ) : ℝ)) := by
        intro s hs a _
        have hya : y a.1.1 < x a.1.1 := ((hmem y a.1).1 a.2).1
        refine ⟨hs.1 a, ?_⟩
        rw [← hs.2.1 _ hya]
        calc s a = (if a.1.1 = a.1.1 then s a else 0) := (if_pos rfl).symm
          _ ≤ _ := Finset.single_le_sum (f := fun b : transportArcs B x y =>
                if b.1.1 = a.1.1 then s b else 0)
              (fun b _ => by have := hs.1 b; split_ifs <;> linarith) (Finset.mem_univ a)
      have hKclosed : IsClosed K := by
        simp only [hKdef, IsTransport, Set.ofPred_and, Set.ofPred_forall]
        refine IsClosed.inter (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a))
          (IsClosed.inter ?_ ?_)
        · refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
          exact continuous_finsetSum _ fun a _ => by
            split_ifs
            exacts [continuous_apply a, continuous_const]
        · refine isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
          exact continuous_finsetSum _ fun a _ => by
            split_ifs
            exacts [continuous_apply a, continuous_const]
      have hKcompact : IsCompact K :=
        (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hKclosed hKsub
      have hcont : ContinuousOn (transportValue B ω x y) K := by
        apply Continuous.continuousOn
        unfold transportValue
        fun_prop
      obtain ⟨sm, hsmK, hsmax⟩ := hKcompact.exists_isMaxOn ⟨s0, hs0⟩ hcont
      have hbound : transportBound B ω x y = (transportValue B ω x y sm : EReal) := by
        unfold transportBound
        apply le_antisymm
        · apply iSup_le
          rintro ⟨s, hs⟩
          exact EReal.coe_le_coe_iff.2 (isMaxOn_iff.1 hsmax s hs)
        · exact le_iSup (fun s : {s // IsTransport B x y s} => (transportValue B ω x y s.1 : EReal))
            ⟨sm, hsmK⟩
      refine ⟨⟨sm, hsmK, hbound⟩, ?_⟩
      rw [hbound, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have := isMaxOn_iff.1 hsmax s0 hs0
      rw [hval0] at this
      linarith
