-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.network_base
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:56.11431+00:00
-- url     : https://prove2.me/submissions/edfcec52-d34f-45a2-ae74-eb1a58434d13

import Mathlib
import Definitions.hex_07.hex_19.Def_SteinitzExchange_Duality_IntegralBaseSet
import Definitions.hex_b1.hex_3b.Def_SteinitzExchange_Duality_Supplement_Network

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement

/-- Murota 1996, p. 305, Lemma 7.1. Let `G = (N, A; V⁺, V⁻)` be a directed graph with disjoint
entrance and exit sets, integer lower and upper capacities `c̲, c̄ : A → ℤ`, and a finite nonempty
`B⁺ ⊆ ℤ^{V⁺}`, and assume that a feasible flow exists. If `B⁺` satisfies (B1), then
`B̃ = {(∂φ)⁻ | φ feasible flow}` of (7.5) satisfies (B1). -/
theorem solution {N A : Type*} [Fintype N] [DecidableEq N] [Fintype A]
    (tail head : A → N) (Vp Vm : Finset N) (hdisj : Disjoint Vp Vm) (lo up : A → ℤ)
    (Bp : Finset (Vp → ℤ)) (hBp : IsIntegralBaseSet Bp)
    (hfeas : (feasibleFlows tail head Vp Vm lo up Bp).Nonempty) :
    IsIntegralBaseSet (inducedBase tail head Vp Vm lo up Bp) := by
      classical
      have hc : ∀ (u w : N), chi u w = if w = u then (1 : ℤ) else 0 := by
        intro u w
        simp [chi, Pi.single_apply]
      have hcp : ∀ (u w : Vp), chi u w = if w = u then (1 : ℤ) else 0 := by
        intro u w
        simp [chi, Pi.single_apply]
      have hcm : ∀ (u w : Vm), chi u w = if w = u then (1 : ℤ) else 0 := by
        intro u w
        simp [chi, Pi.single_apply]
      obtain ⟨_, hB⟩ := hBp
      -- reversed exchange for `Bp`
      have hrev : ∀ x ∈ Bp, ∀ n : ℕ, ∀ y ∈ Bp, ∀ u : Vp, x u < y u →
          (∑ w, (y w - x w).toNat) = n →
          ∃ v : Vp, y v < x v ∧ x + chi u - chi v ∈ Bp := by
        intro x hx n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro y hy u hu hn
          by_cases h : ∃ u0, x u0 < y u0 ∧ (u0 ≠ u ∨ x u + 1 < y u)
          · obtain ⟨u0, hu0, hor⟩ := h
            obtain ⟨v, hv, hmem⟩ := hB y hy x hx u0 (by simp only [Pi.sub_apply]; omega)
            simp only [Pi.sub_apply] at hv
            have hval : ∀ w, (y - chi u0 + chi v) w
                = y w - (if w = u0 then 1 else 0) + (if w = v then 1 else 0) := by
              intro w; simp only [Pi.sub_apply, Pi.add_apply, hcp]
            have hvu : u ≠ v := by rintro rfl; omega
            have hvu0 : u0 ≠ v := by rintro rfl; omega
            have hlt : (∑ w, ((y - chi u0 + chi v) w - x w).toNat) < n := by
              rw [← hn]
              apply Finset.sum_lt_sum
              · intro w _
                rw [hval]
                by_cases h1 : w = u0
                · subst h1
                  simp only [if_true, if_neg hvu0]
                  omega
                · by_cases h2 : w = v
                  · subst h2
                    simp only [if_true, if_neg h1]
                    omega
                  · simp only [if_neg h1, if_neg h2]
                    omega
              · refine ⟨u0, Finset.mem_univ _, ?_⟩
                rw [hval]
                simp only [if_true, if_neg hvu0]
                omega
            have hu' : x u < (y - chi u0 + chi v) u := by
              rw [hval]
              rw [if_neg hvu]
              by_cases h1 : u = u0
              · subst h1
                rcases hor with h2 | h2
                · exact absurd rfl h2
                · simp only [if_true]; omega
              · simp only [if_neg h1]; omega
            obtain ⟨w, hw, hwm⟩ := ih _ hlt _ hmem u hu' rfl
            refine ⟨w, ?_, hwm⟩
            rw [hval] at hw
            by_cases h1 : w = u0
            · subst h1
              simp only [if_true, if_neg hvu0] at hw
              omega
            · rw [if_neg h1] at hw
              split_ifs at hw <;> omega
          · push Not at h
            obtain ⟨v, hv, hmem⟩ := hB y hy x hx u (by simp only [Pi.sub_apply]; omega)
            simp only [Pi.sub_apply] at hv
            refine ⟨v, by omega, ?_⟩
            have hvu : u ≠ v := by rintro rfl; omega
            have hval : ∀ w, (y - chi u + chi v) w
                = y w - (if w = u then 1 else 0) + (if w = v then 1 else 0) := by
              intro w; simp only [Pi.sub_apply, Pi.add_apply, hcp]
            have hle : ∀ w, (y - chi u + chi v) w ≤ x w := by
              intro w
              rw [hval]
              by_cases h1 : w = u
              · subst h1
                simp only [if_true, if_neg hvu]
                have := (h w hu).2
                omega
              · have h3 : y w ≤ x w := by
                  by_contra hcon
                  exact h1 (h w (by omega)).1
                by_cases h2 : w = v
                · subst h2
                  simp only [if_true, if_neg h1]
                  omega
                · simp only [if_neg h1, if_neg h2]
                  omega
            have heq : y - chi u + chi v = x := by
              by_contra hne
              obtain ⟨w, hw⟩ := Function.ne_iff.mp hne
              have hw2 := hle w
              obtain ⟨v', hv', _⟩ := hB x hx _ hmem w
                (by rw [Pi.sub_apply]; omega)
              rw [Pi.sub_apply] at hv'
              have := hle v'
              omega
            have : x + chi u - chi v = y := by
              rw [← heq]; abel
            rw [this]; exact hy
      -- adding a unit segment
      have hunit : ∀ (S : Set (N → ℤ)) (s t : N),
          (∀ x ∈ S, ∀ y ∈ S, ∀ u, y u < x u → ∃ v, x v < y v ∧ x - chi u + chi v ∈ S) →
          (∀ x ∈ {z | z ∈ S ∨ z - (chi s - chi t) ∈ S}, ∀ y ∈ {z | z ∈ S ∨ z - (chi s - chi t) ∈ S},
            ∀ u, y u < x u → ∃ v, x v < y v ∧
              x - chi u + chi v ∈ {z | z ∈ S ∨ z - (chi s - chi t) ∈ S}) := by
        intro S s t hS x hx y hy u hu
        simp only [Set.mem_setOf_eq] at hx hy ⊢
        by_cases hst : s = t
        · subst hst
          simp only [sub_self, sub_zero, or_self] at hx hy ⊢
          exact hS x hx y hy u hu
        have hts : t ≠ s := fun h => hst h.symm
        have hdval : ∀ (z : N → ℤ) w, (z - (chi s - chi t)) w
            = z w - (if w = s then 1 else 0) + (if w = t then 1 else 0) := by
          intro z w; simp only [Pi.sub_apply, hc]; ring
        have hmv : ∀ (z : N → ℤ) (a b w : N), (z - chi a + chi b) w
            = z w - (if w = a then 1 else 0) + (if w = b then 1 else 0) := by
          intro z a b w; simp only [Pi.sub_apply, Pi.add_apply, hc]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · obtain ⟨v, h1, h2⟩ := hS x hx y hy u hu
          exact ⟨v, h1, Or.inl h2⟩
        · -- x ∈ S, y = y0 + d
          obtain ⟨y0, hy0⟩ : ∃ y0, y0 = y - (chi s - chi t) := ⟨_, rfl⟩
          rw [← hy0] at hy
          have hyv : ∀ w, y0 w = y w - (if w = s then 1 else 0) + (if w = t then 1 else 0) := by
            intro w; rw [hy0, hdval]
          have hys : y0 s = y s - 1 := by rw [hyv]; simp [hst]
          have hyt : y0 t = y t + 1 := by rw [hyv]; simp [hts]
          have hyo : ∀ w, w ≠ s → w ≠ t → y0 w = y w := by
            intro w h1 h2; rw [hyv]; simp [h1, h2]
          by_cases hut : u = t
          · subst hut
            by_cases hs : x s ≤ y0 s
            · refine ⟨s, by omega, Or.inr ?_⟩
              have : x - chi u + chi s - (chi s - chi u) = x := by abel
              rw [this]; exact hx
            · obtain ⟨v, h1, h2⟩ := hS x hx y0 hy s (by omega)
              have hvs : v ≠ s := by rintro rfl; omega
              have hvt : v ≠ u := by rintro rfl; omega
              refine ⟨v, by rw [← hyo v hvs hvt]; exact h1, Or.inr ?_⟩
              have : x - chi u + chi v - (chi s - chi u) = x - chi s + chi v := by abel
              rw [this]; exact h2
          · have hu0 : y0 u < x u := by
              by_cases hus : u = s
              · subst hus; omega
              · rw [hyo u hus hut]; exact hu
            obtain ⟨v, h1, h2⟩ := hS x hx y0 hy u hu0
            by_cases hvt : v = t
            · subst hvt
              by_cases h3 : x v < y v
              · exact ⟨v, h3, Or.inl h2⟩
              by_cases hs : x s ≤ y0 s
              · refine ⟨s, by omega, Or.inr ?_⟩
                have : x - chi u + chi s - (chi s - chi v) = x - chi u + chi v := by abel
                rw [this]; exact h2
              · obtain ⟨v', h4, h5⟩ := hS _ h2 y0 hy s (by
                  rw [hmv, if_neg hst]
                  by_cases hus : s = u
                  · subst hus; simp only [if_true]; omega
                  · simp only [if_neg hus]; omega)
                rw [hmv] at h4
                have hv's : v' ≠ s := by
                  rintro rfl
                  rw [if_neg hst] at h4
                  by_cases hus : v' = u
                  · subst hus; simp only [if_true] at h4; omega
                  · simp only [if_neg hus] at h4; omega
                have hv't : v' ≠ v := by
                  rintro rfl
                  simp only [if_true, if_neg (show v' ≠ u from fun h => hut h.symm)] at h4
                  omega
                have hv'u : v' ≠ u := by
                  rintro rfl
                  simp only [if_true, if_neg hv't] at h4
                  omega
                rw [if_neg hv'u, if_neg hv't] at h4
                refine ⟨v', by rw [← hyo v' hv's hv't]; omega, Or.inr ?_⟩
                have : x - chi u + chi v' - (chi s - chi v)
                  = x - chi u + chi v - chi s + chi v' := by abel
                rw [this]; exact h5
            · refine ⟨v, ?_, Or.inl h2⟩
              by_cases hvs : v = s
              · subst hvs; omega
              · rw [← hyo v hvs hvt]; exact h1
        · -- x = x0 + d, y ∈ S
          obtain ⟨x0, hx0⟩ : ∃ x0, x0 = x - (chi s - chi t) := ⟨_, rfl⟩
          rw [← hx0] at hx
          have hxv : ∀ w, x0 w = x w - (if w = s then 1 else 0) + (if w = t then 1 else 0) := by
            intro w; rw [hx0, hdval]
          have hxs : x0 s = x s - 1 := by rw [hxv]; simp [hst]
          have hxt : x0 t = x t + 1 := by rw [hxv]; simp [hts]
          have hxo : ∀ w, w ≠ s → w ≠ t → x0 w = x w := by
            intro w h1 h2; rw [hxv]; simp [h1, h2]
          by_cases hus : u = s
          · subst hus
            by_cases ht : x0 t ≤ y t
            · refine ⟨t, by omega, Or.inl ?_⟩
              have : x - chi u + chi t = x0 := by rw [hx0]; abel
              rw [this]; exact hx
            · obtain ⟨v, h1, h2⟩ := hS x0 hx y hy t (by omega)
              have hvs : v ≠ u := by rintro rfl; omega
              have hvt : v ≠ t := by rintro rfl; omega
              refine ⟨v, by rw [← hxo v hvs hvt]; exact h1, Or.inl ?_⟩
              have : x - chi u + chi v = x0 - chi t + chi v := by rw [hx0]; abel
              rw [this]; exact h2
          · have hu0 : y u < x0 u := by
              by_cases hut : u = t
              · subst hut; omega
              · rw [hxo u hus hut]; exact hu
            obtain ⟨v, h1, h2⟩ := hS x0 hx y hy u hu0
            by_cases hvs : v = s
            · subst hvs
              by_cases h3 : x v < y v
              · refine ⟨v, h3, Or.inr ?_⟩
                have : x - chi u + chi v - (chi v - chi t) = x0 - chi u + chi v := by
                  rw [hx0]; abel
                rw [this]; exact h2
              by_cases ht : x0 t ≤ y t
              · refine ⟨t, by omega, Or.inl ?_⟩
                have : x - chi u + chi t = x0 - chi u + chi v := by rw [hx0]; abel
                rw [this]; exact h2
              · obtain ⟨v', h4, h5⟩ := hS _ h2 y hy t (by
                  rw [hmv, if_neg hts]
                  by_cases hut : t = u
                  · subst hut; simp only [if_true]; omega
                  · simp only [if_neg hut]; omega)
                rw [hmv] at h4
                have hv't : v' ≠ t := by
                  rintro rfl
                  rw [if_neg hts] at h4
                  by_cases hut : v' = u
                  · subst hut; simp only [if_true] at h4; omega
                  · simp only [if_neg hut] at h4; omega
                have hv's : v' ≠ v := by
                  rintro rfl
                  simp only [if_true, if_neg (show v' ≠ u from fun h => hus h.symm)] at h4
                  omega
                have hv'u : v' ≠ u := by
                  rintro rfl
                  simp only [if_true, if_neg hv's] at h4
                  omega
                rw [if_neg hv'u, if_neg hv's] at h4
                refine ⟨v', by rw [← hxo v' hv's hv't]; omega, Or.inl ?_⟩
                have : x - chi u + chi v' = x0 - chi u + chi v - chi t + chi v' := by
                  rw [hx0]; abel
                rw [this]; exact h5
            · refine ⟨v, ?_, Or.inr ?_⟩
              · by_cases hvt : v = t
                · subst hvt; omega
                · rw [← hxo v hvs hvt]; exact h1
              · have : x - chi u + chi v - (chi s - chi t) = x0 - chi u + chi v := by
                  rw [hx0]; abel
                rw [this]; exact h2
        · obtain ⟨v, h1, h2⟩ := hS _ hx _ hy u (by rw [hdval, hdval]; omega)
          rw [hdval, hdval] at h1
          refine ⟨v, by omega, Or.inr ?_⟩
          have : x - chi u + chi v - (chi s - chi t) = x - (chi s - chi t) - chi u + chi v := by abel
          rw [this]; exact h2
      -- adding a long segment
      have hseg : ∀ (S : Set (N → ℤ)) (s t : N) (l : ℤ),
          (∀ x ∈ S, ∀ y ∈ S, ∀ u, y u < x u → ∃ v, x v < y v ∧ x - chi u + chi v ∈ S) →
          ∀ n : ℕ, (∀ x ∈ {z | ∃ z0 ∈ S, ∃ k : ℤ, l ≤ k ∧ k ≤ l + n ∧ z = z0 + k • (chi s - chi t)},
            ∀ y ∈ {z | ∃ z0 ∈ S, ∃ k : ℤ, l ≤ k ∧ k ≤ l + n ∧ z = z0 + k • (chi s - chi t)},
            ∀ u, y u < x u → ∃ v, x v < y v ∧ x - chi u + chi v ∈
              {z | ∃ z0 ∈ S, ∃ k : ℤ, l ≤ k ∧ k ≤ l + n ∧ z = z0 + k • (chi s - chi t)}) := by
        intro S s t l hS n
        induction n with
        | zero =>
          rintro x ⟨x0, hx0, k, hk1, hk2, rfl⟩ y ⟨y0, hy0, k', hk1', hk2', rfl⟩ u hu
          have e1 : k = l := by push_cast at hk2; omega
          have e2 : k' = l := by push_cast at hk2'; omega
          subst e1
          rw [e2] at hu ⊢
          rw [Pi.add_apply, Pi.add_apply] at hu
          obtain ⟨v, h1, h2⟩ := hS x0 hx0 y0 hy0 u (by omega)
          refine ⟨v, by rw [Pi.add_apply, Pi.add_apply]; omega, _, h2, k, le_refl _, by simp, ?_⟩
          abel
        | succ n ih =>
          have key := hunit _ s t ih
          have hEq : {z | ∃ z0 ∈ S, ∃ k : ℤ, l ≤ k ∧ k ≤ l + ((n + 1 : ℕ) : ℤ) ∧
                z = z0 + k • (chi s - chi t)}
              = {z | z ∈ {z | ∃ z0 ∈ S, ∃ k : ℤ, l ≤ k ∧ k ≤ l + (n : ℤ) ∧
                  z = z0 + k • (chi s - chi t)} ∨ z - (chi s - chi t) ∈
                  {z | ∃ z0 ∈ S, ∃ k : ℤ, l ≤ k ∧ k ≤ l + (n : ℤ) ∧
                  z = z0 + k • (chi s - chi t)}} := by
            ext z
            simp only [Set.mem_setOf_eq]
            constructor
            · rintro ⟨z0, hz0, k, h1, h2, rfl⟩
              push_cast at h2
              by_cases h3 : k ≤ l + n
              · exact Or.inl ⟨z0, hz0, k, h1, h3, rfl⟩
              · refine Or.inr ⟨z0, hz0, k - 1, by omega, by omega, ?_⟩
                rw [sub_smul, one_smul]; abel
            · rintro (⟨z0, hz0, k, h1, h2, h3⟩ | ⟨z0, hz0, k, h1, h2, h3⟩)
              · exact ⟨z0, hz0, k, h1, by push_cast; omega, h3⟩
              · refine ⟨z0, hz0, k + 1, by omega, by push_cast; omega, ?_⟩
                rw [add_smul, one_smul, ← add_assoc, ← h3]; abel
          rw [hEq]
          exact key
      -- extension by zero
      obtain ⟨ext0, hext⟩ : ∃ ext0 : (Vp → ℤ) → N → ℤ,
          ∀ b w, ext0 b w = if h : w ∈ Vp then b ⟨w, h⟩ else 0 := ⟨fun b w => _, fun b w => rfl⟩
      have hextin : ∀ b (w : Vp), ext0 b w = b w := by
        intro b w; rw [hext, dif_pos w.2]
      have hextout : ∀ b (w : N), w ∉ Vp → ext0 b w = 0 := by
        intro b w hw; rw [hext, dif_neg hw]
      -- all arcs
      have harcs : ∀ T : Finset A,
          (∀ x ∈ {z | ∃ b ∈ Bp, ∃ φ : A → ℤ, (∀ a ∈ T, lo a ≤ φ a ∧ φ a ≤ up a) ∧
              z = ∑ a ∈ T, φ a • (chi (tail a) - chi (head a)) - ext0 b},
            ∀ y ∈ {z | ∃ b ∈ Bp, ∃ φ : A → ℤ, (∀ a ∈ T, lo a ≤ φ a ∧ φ a ≤ up a) ∧
              z = ∑ a ∈ T, φ a • (chi (tail a) - chi (head a)) - ext0 b},
            ∀ u, y u < x u → ∃ v, x v < y v ∧ x - chi u + chi v ∈
              {z | ∃ b ∈ Bp, ∃ φ : A → ℤ, (∀ a ∈ T, lo a ≤ φ a ∧ φ a ≤ up a) ∧
              z = ∑ a ∈ T, φ a • (chi (tail a) - chi (head a)) - ext0 b}) := by
        intro T
        induction T using Finset.induction_on with
        | empty =>
          rintro x ⟨b, hb, φ, -, rfl⟩ y ⟨c, hc', ψ, -, rfl⟩ u hu
          simp only [Finset.sum_empty, zero_sub, Pi.neg_apply] at hu ⊢
          by_cases huV : u ∈ Vp
          · have h1 := hextin b ⟨u, huV⟩
            have h2 := hextin c ⟨u, huV⟩
            simp only at h1 h2
            obtain ⟨v, hv, hm⟩ := hrev b hb _ c hc' ⟨u, huV⟩ (by omega) rfl
            refine ⟨v, ?_, _, hm, φ, by simp, ?_⟩
            · rw [hextin, hextin]; omega
            · funext w
              simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, hc]
              by_cases hw : w ∈ Vp
              · have e1 := hextin b ⟨w, hw⟩
                have e2 := hextin (b + chi ⟨u, huV⟩ - chi v) ⟨w, hw⟩
                simp only [Pi.add_apply, Pi.sub_apply, hcp, Subtype.ext_iff] at e1 e2
                rw [e1, e2]; ring
              · have hwu : w ≠ u := by rintro rfl; exact hw huV
                have hwv : w ≠ v := by rintro rfl; exact hw v.2
                rw [hextout _ _ hw, hextout _ _ hw, if_neg hwu, if_neg hwv]; ring
          · rw [hextout _ _ huV, hextout _ _ huV] at hu
            omega
        | insert a T haT ih =>
          by_cases hle : lo a ≤ up a
          · have key := hseg _ (tail a) (head a) (lo a) ih (up a - lo a).toNat
            have hEq : {z | ∃ b ∈ Bp, ∃ φ : A → ℤ, (∀ a' ∈ insert a T, lo a' ≤ φ a' ∧ φ a' ≤ up a') ∧
                z = ∑ a' ∈ insert a T, φ a' • (chi (tail a') - chi (head a')) - ext0 b}
                = {z | ∃ z0 ∈ {z | ∃ b ∈ Bp, ∃ φ : A → ℤ, (∀ a ∈ T, lo a ≤ φ a ∧ φ a ≤ up a) ∧
                  z = ∑ a ∈ T, φ a • (chi (tail a) - chi (head a)) - ext0 b},
                  ∃ k : ℤ, lo a ≤ k ∧ k ≤ lo a + ((up a - lo a).toNat : ℤ) ∧
                  z = z0 + k • (chi (tail a) - chi (head a))} := by
              ext z
              simp only [Set.mem_setOf_eq]
              constructor
              · rintro ⟨b, hb, φ, hφ, rfl⟩
                have h0 := hφ a (Finset.mem_insert_self _ _)
                refine ⟨_, ⟨b, hb, φ, fun a' ha' => hφ a' (Finset.mem_insert_of_mem ha'), rfl⟩,
                  φ a, h0.1, by omega, ?_⟩
                rw [Finset.sum_insert haT]; abel
              · rintro ⟨_, ⟨b, hb, φ, hφ, rfl⟩, k, hk1, hk2, rfl⟩
                have hne : ∀ a' ∈ T, a' ≠ a := by rintro a' ha' rfl; exact haT ha'
                refine ⟨b, hb, Function.update φ a k, ?_, ?_⟩
                · intro a' ha'
                  rcases Finset.mem_insert.mp ha' with rfl | h
                  · rw [Function.update_self]; omega
                  · rw [Function.update_of_ne (hne a' h)]; exact hφ a' h
                · rw [Finset.sum_insert haT, Function.update_self]
                  have : ∑ x ∈ T, Function.update φ a k x • (chi (tail x) - chi (head x))
                      = ∑ x ∈ T, φ x • (chi (tail x) - chi (head x)) := by
                    refine Finset.sum_congr rfl fun a' ha' => ?_
                    rw [Function.update_of_ne (hne a' ha')]
                  rw [this]; abel
            rw [hEq]
            exact key
          · rintro x ⟨b, hb, φ, hφ, rfl⟩
            have := hφ a (Finset.mem_insert_self _ _)
            omega
      have hbd : ∀ (φ : A → ℤ) (w : N),
          boundary tail head φ w = (∑ a, φ a • (chi (tail a) - chi (head a))) w := by
        intro φ w
        simp only [boundary, Finset.sum_filter, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, hc,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, eq_comm]
      have hmem : ∀ x, x ∈ inducedBase tail head Vp Vm lo up Bp ↔
          ∃ φ, IsFeasibleFlow tail head Vp Vm lo up Bp φ ∧ exitBd tail head Vm φ = x := by
        intro x
        simp only [inducedBase, feasibleFlows, Finset.mem_image, Finset.mem_filter,
          Fintype.mem_piFinset, Finset.mem_Icc]
        constructor
        · rintro ⟨φ, ⟨_, h⟩, h'⟩
          exact ⟨φ, h, h'⟩
        · rintro ⟨φ, h, h'⟩
          exact ⟨φ, ⟨h.1, h⟩, h'⟩
      refine ⟨?_, ?_⟩
      · unfold inducedBase
        exact hfeas.image _
      intro x hx y hy u hu
      rw [hmem] at hx hy
      obtain ⟨φ, hφ, hφx⟩ := hx
      obtain ⟨ψ, hψ, hψy⟩ := hy
      rw [Pi.sub_apply] at hu
      have hzero : ∀ χ, IsFeasibleFlow tail head Vp Vm lo up Bp χ → ∀ w, w ∉ Vm →
          (∑ a, χ a • (chi (tail a) - chi (head a)) - ext0 (entranceBd tail head Vp χ)) w = 0 := by
        intro χ hχ w hw
        rw [Pi.sub_apply, ← hbd]
        by_cases hwp : w ∈ Vp
        · have := hextin (entranceBd tail head Vp χ) ⟨w, hwp⟩
          simp only [entranceBd] at this
          simp only [entranceBd, this, sub_self]
        · rw [hextout _ _ hwp, hχ.2.1 w hwp hw, sub_self]
      have hdj : ∀ w, w ∈ Vm → w ∉ Vp := fun w h h' => Finset.disjoint_left.mp hdisj h' h
      have hin : ∀ χ, ∀ w : Vm,
          (∑ a, χ a • (chi (tail a) - chi (head a)) - ext0 (entranceBd tail head Vp χ)) w
            = exitBd tail head Vm χ w := by
        intro χ w
        rw [Pi.sub_apply, ← hbd, hextout _ _ (hdj w w.2), sub_zero]
        rfl
      obtain ⟨v, hv, b, hb, θ, hθ, hEq⟩ := harcs Finset.univ _
        ⟨_, hφ.2.2, φ, fun a _ => hφ.1 a, rfl⟩ _ ⟨_, hψ.2.2, ψ, fun a _ => hψ.1 a, rfl⟩ (u : N)
        (by rw [hin, hin, hφx, hψy]; omega)
      have hvm : v ∈ Vm := by
        by_contra hcon
        rw [hzero φ hφ v hcon, hzero ψ hψ v hcon] at hv
        omega
      have hθv : ∀ w, boundary tail head θ w = ((∑ a, φ a • (chi (tail a) - chi (head a))
          - ext0 (entranceBd tail head Vp φ)) w - (if w = (u : N) then 1 else 0)
          + (if w = v then 1 else 0)) + ext0 b w := by
        intro w
        have := congrFun hEq w
        rw [Pi.add_apply, Pi.sub_apply _ (chi (u : N)), Pi.sub_apply _ (ext0 b), hc, hc,
          ← hbd] at this
        omega
      refine ⟨⟨v, hvm⟩, ?_, ?_⟩
      · have h1 := hin φ ⟨v, hvm⟩
        have h2 := hin ψ ⟨v, hvm⟩
        rw [hφx] at h1
        rw [hψy] at h2
        simp only at h1 h2
        rw [Pi.sub_apply, ← h1, ← h2]
        omega
      · rw [hmem]
        refine ⟨θ, ⟨fun a => hθ a (Finset.mem_univ _), ?_, ?_⟩, ?_⟩
        · intro w hwp hwm
          rw [hθv, hzero φ hφ w hwm, hextout _ _ hwp, if_neg, if_neg]
          · ring
          · rintro rfl; exact hwm hvm
          · rintro rfl; exact hwm u.2
        · have : entranceBd tail head Vp θ = b := by
            funext w
            have hwm : (w : N) ∉ Vm := fun h => hdj _ h w.2
            have hwu : (w : N) ≠ u := by intro h; exact hwm (h ▸ u.2)
            have hwv : (w : N) ≠ v := by intro h; exact hwm (h ▸ hvm)
            unfold entranceBd
            rw [hθv, hzero φ hφ w hwm, hextin, if_neg hwu, if_neg hwv]
            ring
          rw [this]; exact hb
        · funext w
          unfold exitBd
          rw [hθv, hin, hφx, hextout _ _ (hdj _ w.2)]
          simp only [Pi.add_apply, Pi.sub_apply, hcm, Subtype.ext_iff]
          ring
