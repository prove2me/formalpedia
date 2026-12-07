-- Prove2me | solution 1 for MultiStageAlloc.Supplement.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:10:09.130879+00:00
-- url     : https://prove2.me/submissions/448cf332-99db-493a-8456-2db692994502

import Mathlib
import Definitions.hex_32.hex_38.Def_MultiStageAlloc_Supplement_StageProgramMCA

open MultiStageAlloc
open MultiStageAlloc.Supplement

/-- **Lemma 3 (Disposing Smallest Price).** Feng & Niazadeh, *Batching and Optimal Multi-stage
Bipartite Allocations*, arXiv:2211.16581v1, p.28. Fix `k ∈ [K - 1]` and let `(x, y, z)` be an
optimal solution of (P^MCA_k). For every advertiser `j` and `τ ∈ [T]`, if
`η^(k-1)_{j,τ} - y_{j,τ} > 0` then `H_{j,τ}(x, y) = 1`.

**Formalization Note.** The state `η` is any vector with `η ≥ 0` and `∑_{τ ∈ [T]} η_{j,τ} ≤ 1` for
each `j`, which every state `η^(k-1)` of a run of Algorithm 2 satisfies. -/
theorem solution {U C V : Type*} [Fintype U] [Fintype C] [Fintype V] {K : ℕ}
    (I : MCAInstance U C V K) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k < K) (η : V → ℕ → ℝ)
    (hη0 : ∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 ≤ η j τ)
    (hη1 : ∀ j, ∑ τ ∈ Finset.Icc 1 I.T, η j τ ≤ 1)
    (x : U → C → V → ℝ) (y : V → ℕ → ℝ) (z : U → C → ℝ)
    (hopt : IsMCAStageOptimal I k η x y z) :
    ∀ j τ, τ ∈ Finset.Icc 1 I.T → 0 < η j τ - y j τ → levelH I k x y j τ = 1 := by
      classical
      intro j τ hτ hpos
      obtain ⟨hfeas, hmax⟩ := hopt
      obtain ⟨hx0, hy0, hz0, hxb, hzb, hsum, hzsum, hxξ, hyη⟩ := id hfeas
      have hτ1 : 1 ≤ τ := (Finset.mem_Icc.mp hτ).1
      have hτT : τ ≤ I.T := (Finset.mem_Icc.mp hτ).2
      have wmono_lt : ∀ a b, a < b → b ≤ I.T → I.wgrid a < I.wgrid b := by
        intro a b hab
        induction b, hab using Nat.le_induction with
        | base => intro hb; exact I.wgrid_lt a (by omega)
        | succ n hn ih => intro hb; exact lt_trans (ih (by omega)) (I.wgrid_lt n (by omega))
      have wle_iff : ∀ a b, a ≤ I.T → b ≤ I.T → (I.wgrid a ≤ I.wgrid b ↔ a ≤ b) := by
        intro a b ha hb
        constructor
        · intro h; by_contra hc; exact absurd h (not_le.mpr (wmono_lt b a (not_le.mp hc) ha))
        · intro h; rcases h.lt_or_eq with h | h
          · exact (wmono_lt a b h hb).le
          · rw [h]
      have hΔpos : ∀ t ∈ Finset.Icc 1 I.T, 0 < I.wgrid t - I.wgrid (t-1) := by
        intro t ht
        have h1 := Finset.mem_Icc.mp ht
        have := wmono_lt (t-1) t (by omega) h1.2
        linarith
      have hF : ∀ a ε : ℝ, 0 ≤ a → 0 < ε → a + ε ≤ 1 → regF K k (a + ε) - regF K k a < ε := by
        intro a ε ha hε hb
        have hm1 : (1:ℝ) ≤ ((K - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - k)
        have hfeq : ∀ t, regPoly K k t = (1 - (1 - t) / ((K - k : ℕ) : ℝ)) ^ (K - k) := by
          intro t; simp [regPoly, hkK]
        have hcont : Continuous (fun t => regPoly K k t) := by
          have : (fun t => regPoly K k t) = fun t => (1 - (1 - t) / ((K - k : ℕ) : ℝ)) ^ (K - k) :=
            funext hfeq
          rw [this]; fun_prop
        have hsub : regF K k (a + ε) - regF K k a = ∫ t in a..(a+ε), regPoly K k t := by
          unfold regF
          exact intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
            (hcont.intervalIntegrable _ _)
        rw [hsub]
        have hlt : (∫ t in a..(a+ε), regPoly K k t) < ∫ t in a..(a+ε), (1:ℝ) := by
          apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
            (by linarith) hcont.continuousOn continuousOn_const
          · intro t ht
            rw [hfeq]
            apply pow_le_one₀
            · have : (1 - t) / ((K - k : ℕ) : ℝ) ≤ 1 := by
                rw [div_le_one (by linarith)]; linarith [ht.1]
              linarith
            · have : 0 ≤ (1 - t) / ((K - k : ℕ) : ℝ) := div_nonneg (by linarith [ht.2]) (by linarith)
              linarith
          · refine ⟨a, ⟨le_refl _, by linarith⟩, ?_⟩
            rw [hfeq]
            apply pow_lt_one₀
            · have : (1 - a) / ((K - k : ℕ) : ℝ) ≤ 1 := by
                rw [div_le_one (by linarith)]; linarith
              linarith
            · have : 0 < (1 - a) / ((K - k : ℕ) : ℝ) := div_pos (by linarith) (by linarith)
              linarith
            · omega
        simpa using hlt
      have hHnn : ∀ (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ), (∀ i c j, 0 ≤ x' i c j) →
          (∀ j τ, 0 ≤ y' j τ) → ∀ j' t, 0 ≤ levelH I k x' y' j' t := by
        intro x' y' hx hy j' t
        unfold levelH
        apply add_nonneg
        · apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro c _
          split_ifs <;> simp [hx]
        · apply Finset.sum_nonneg; intro t' _; exact hy _ _
      have hHle : ∀ x' y' z', MCAStageFeasible I k η x' y' z' → ∀ j' t, 1 ≤ t →
          levelH I k x' y' j' t ≤ 1 := by
        intro x' y' z' hf j' t ht
        obtain ⟨hx, hy, -, -, -, hs, -⟩ := hf
        refine le_trans ?_ (hs j')
        unfold levelH
        apply add_le_add
        · apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro c _
          split_ifs <;> simp [hx]
        · apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro t' ht'; simp only [Finset.mem_Icc] at ht' ⊢; omega
          · intro t' _ _; exact hy _ _
      have htele : ∀ σ n, σ ≤ n → n ≤ I.T → ∑ t ∈ Finset.Icc 1 I.T,
          (if σ < t ∧ t ≤ n then I.wgrid t - I.wgrid (t-1) else 0) = I.wgrid n - I.wgrid σ := by
        intro σ n hσn
        induction n, hσn using Nat.le_induction with
        | base =>
          intro _
          rw [sub_self]
          apply Finset.sum_eq_zero; intro t _; rw [if_neg (by omega)]
        | succ n hn ih =>
          intro hn1
          have h1 : ∀ t ∈ Finset.Icc 1 I.T,
              (if σ < t ∧ t ≤ n + 1 then I.wgrid t - I.wgrid (t-1) else 0) =
              (if σ < t ∧ t ≤ n then I.wgrid t - I.wgrid (t-1) else 0) +
              (if n + 1 = t then I.wgrid t - I.wgrid (t-1) else 0) := by
            intro t _
            by_cases h3 : n + 1 = t
            · subst h3
              rw [if_pos ⟨by omega, le_refl _⟩, if_neg (by omega), if_pos rfl, zero_add]
            · rw [if_neg h3, add_zero]
              by_cases h2 : σ < t ∧ t ≤ n
              · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
              · rw [if_neg h2, if_neg (by omega)]
          rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ih (by omega), Finset.sum_ite_eq]
          rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, hn1⟩)]
          simp only [Nat.add_sub_cancel]; ring
      have core : ∀ (x' : U → C → V → ℝ) (y' : V → ℕ → ℝ) (z' : U → C → ℝ) (σ : ℕ) (ε : ℝ),
          MCAStageFeasible I k η x' y' z' → σ < τ → 0 < ε →
          (∀ j' t, t ∈ Finset.Icc 1 I.T → levelH I k x' y' j' t =
            levelH I k x y j' t + (if j' = j ∧ σ < t ∧ t ≤ τ then ε else 0)) →
          (∑ i ∈ batchSet I k, ∑ c, ∑ j, I.price i c j * x' i c j) -
            (∑ j, ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j t - y' j t))
            = (∑ i ∈ batchSet I k, ∑ c, ∑ j, I.price i c j * x i c j) -
              (∑ j, ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j t - y j t)) +
              (I.wgrid τ - I.wgrid σ) * ε → False := by
        intro x' y' z' σ ε hf' hστ hε hH hlin
        have hle := hmax x' y' z' hf'
        unfold mcaStageObj at hle
        have hterm : ∀ j' t, t ∈ Finset.Icc 1 I.T →
            (I.wgrid t - I.wgrid (t - 1)) * regF K k (levelH I k x' y' j' t) ≤
            (I.wgrid t - I.wgrid (t - 1)) * regF K k (levelH I k x y j' t) +
            (if j' = j ∧ σ < t ∧ t ≤ τ then (I.wgrid t - I.wgrid (t-1)) * ε else 0) ∧
            (j' = j ∧ σ < t ∧ t ≤ τ →
            (I.wgrid t - I.wgrid (t - 1)) * regF K k (levelH I k x' y' j' t) <
            (I.wgrid t - I.wgrid (t - 1)) * regF K k (levelH I k x y j' t) +
            (I.wgrid t - I.wgrid (t-1)) * ε) := by
          intro j' t ht
          have hlt : j' = j ∧ σ < t ∧ t ≤ τ →
              (I.wgrid t - I.wgrid (t - 1)) * regF K k (levelH I k x' y' j' t) <
              (I.wgrid t - I.wgrid (t - 1)) * regF K k (levelH I k x y j' t) +
              (I.wgrid t - I.wgrid (t-1)) * ε := by
            intro hc
            have h1 := hΔpos t ht
            have h2 := hHle x' y' z' hf' j' t (Finset.mem_Icc.mp ht).1
            rw [hH j' t ht, if_pos hc] at h2 ⊢
            have hb := hF (levelH I k x y j' t) ε (hHnn x y hx0 hy0 j' t) hε h2
            have := mul_lt_mul_of_pos_left hb h1
            rw [mul_sub] at this
            linarith
          refine ⟨?_, hlt⟩
          by_cases hc : j' = j ∧ σ < t ∧ t ≤ τ
          · rw [if_pos hc]; exact (hlt hc).le
          · rw [if_neg hc, hH j' t ht, if_neg hc, add_zero, add_zero]
        have htel := htele σ τ hστ.le hτT
        have hrhs : (I.wgrid τ - I.wgrid σ) * ε = ∑ j', ∑ t ∈ Finset.Icc 1 I.T,
            (if j' = j ∧ σ < t ∧ t ≤ τ then (I.wgrid t - I.wgrid (t-1)) * ε else 0) := by
          rw [← htel, Finset.sum_mul]
          rw [Finset.sum_eq_single j]
          · apply Finset.sum_congr rfl; intro t _
            by_cases h : σ < t ∧ t ≤ τ
            · rw [if_pos h, if_pos ⟨rfl, h⟩]
            · rw [if_neg h, if_neg (fun h' => h h'.2), zero_mul]
          · intro b _ hb; apply Finset.sum_eq_zero; intro t _; rw [if_neg (fun h' => hb h'.1)]
          · simp
        have hR : (∑ j', ∑ t ∈ Finset.Icc 1 I.T, (I.wgrid t - I.wgrid (t - 1)) *
            regF K k (levelH I k x' y' j' t)) < (∑ j', ∑ t ∈ Finset.Icc 1 I.T,
            (I.wgrid t - I.wgrid (t - 1)) * regF K k (levelH I k x y j' t)) +
            (I.wgrid τ - I.wgrid σ) * ε := by
          rw [hrhs, ← Finset.sum_add_distrib]
          apply Finset.sum_lt_sum
          · intro j' _
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun t ht => (hterm j' t ht).1)
          · refine ⟨j, Finset.mem_univ _, ?_⟩
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_lt_sum (fun t ht => (hterm j t ht).1)
            refine ⟨τ, hτ, ?_⟩
            rw [if_pos ⟨rfl, hστ, le_refl _⟩]
            exact (hterm j τ hτ).2 ⟨rfl, hστ, le_refl _⟩
        linarith
      by_contra hne
      have hHlt : levelH I k x y j τ < 1 := lt_of_le_of_ne (hHle x y z hfeas j τ hτ1) hne
      by_cases hb : ∃ σ ∈ Finset.Icc 1 I.T, σ < τ ∧ 0 < y j σ
      · obtain ⟨σ, hσ, hστ, hyσ⟩ := hb
        set ε := min (y j σ) (η j τ - y j τ) with hε
        have hε0 : 0 < ε := lt_min hyσ hpos
        have hε1 : ε ≤ y j σ := min_le_left _ _
        have hε2 : ε ≤ η j τ - y j τ := min_le_right _ _
        have hστne : σ ≠ τ := by omega
        set y' : V → ℕ → ℝ := fun j' t => y j' t + (if j' = j ∧ t = τ then ε else 0) -
          (if j' = j ∧ t = σ then ε else 0) with hy'
        have hsumy : ∀ j' (s : Finset ℕ), ∑ t ∈ s, y' j' t = ∑ t ∈ s, y j' t +
            (if j' = j ∧ τ ∈ s then ε else 0) - (if j' = j ∧ σ ∈ s then ε else 0) := by
          intro j' s
          simp only [y', Finset.sum_sub_distrib, Finset.sum_add_distrib]
          rcases eq_or_ne j' j with rfl | hj
          · simp [Finset.sum_ite_eq']
          · simp [hj]
        refine core x y' z σ ε ⟨hx0, ?_, hz0, hxb, hzb, ?_, hzsum, hxξ, ?_⟩ hστ hε0 ?_ ?_
        · intro j' t
          by_cases h2 : j' = j ∧ t = σ
          · obtain ⟨rfl, rfl⟩ := h2
            simp [y', hστne]; linarith
          · simp only [y', h2, if_false]; split_ifs <;> linarith [hy0 j' t]
        · intro j'
          rw [hsumy j']
          have := hsum j'
          simp only [hτ, hσ, and_true]
          split_ifs <;> linarith
        · intro j' t ht
          have := hyη j' t ht
          simp only [y']
          by_cases h1 : j' = j ∧ t = τ
          · obtain ⟨rfl, rfl⟩ := h1
            simp [hστne.symm]; linarith
          · rw [if_neg h1]; split_ifs <;> linarith
        · intro j' t ht
          have ht' := Finset.mem_Icc.mp ht
          unfold levelH
          rw [hsumy j']
          rcases eq_or_ne j' j with rfl | hj
          · simp only [true_and, Finset.mem_Icc]
            by_cases h1 : t ≤ σ
            · rw [if_pos ⟨by omega, hτT⟩, if_pos ⟨h1, by omega⟩, if_neg (by omega)]; ring
            · by_cases h2 : t ≤ τ
              · rw [if_pos ⟨h2, hτT⟩, if_neg (by omega), if_pos ⟨by omega, h2⟩]; ring
              · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
          · simp [hj]
        · have hL2 : ∀ j', ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j' t - y' j' t) =
              ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j' t - y j' t) -
              (if j' = j then I.wgrid τ * ε else 0) + (if j' = j then I.wgrid σ * ε else 0) := by
            intro j'
            rcases eq_or_ne j' j with rfl | hj
            · simp only [y', mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
              simp [mul_ite, Finset.sum_ite_eq', hτ, hσ]
              ring
            · simp [y', hj]
          simp only [hL2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          ring
      have hybump : ∀ ε : ℝ, ∀ j' (s : Finset ℕ), ∑ t ∈ s, (y j' t + (if j' = j ∧ t = τ then ε else 0))
          = ∑ t ∈ s, y j' t + (if j' = j ∧ τ ∈ s then ε else 0) := by
        intro ε j' s
        simp only [Finset.sum_add_distrib]
        rcases eq_or_ne j' j with rfl | hj
        · simp [Finset.sum_ite_eq']
        · simp [hj]
      have hL2bump : ∀ ε : ℝ, (∑ j', ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j' t -
          (y j' t + (if j' = j ∧ t = τ then ε else 0)))) =
          (∑ j', ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j' t - y j' t)) - I.wgrid τ * ε := by
        intro ε
        have hL2 : ∀ j', ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j' t -
            (y j' t + (if j' = j ∧ t = τ then ε else 0))) =
            ∑ t ∈ Finset.Icc 1 I.T, I.wgrid t * (η j' t - y j' t) -
            (if j' = j then I.wgrid τ * ε else 0) := by
          intro j'
          rcases eq_or_ne j' j with rfl | hj
          · simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            simp [mul_ite, Finset.sum_ite_eq', hτ]
            ring
          · simp [hj]
        simp only [hL2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases hc : ∃ i c, I.batch i = k ∧ I.price i c j < I.wgrid τ ∧ 0 < x i c j
      · obtain ⟨i0, c0, hi0, hp, hxp⟩ := hc
        obtain ⟨σ, hσ, hpσ⟩ := I.price_mem i0 c0 j
        have hσT := (Finset.mem_Icc.mp hσ)
        have hστ : σ < τ := by
          by_contra h
          have := (wle_iff τ σ hτT hσT.2).mpr (not_lt.mp h)
          linarith
        have hi0S : i0 ∈ batchSet I k := by simp [batchSet, hi0]
        set ε := min (x i0 c0 j) (η j τ - y j τ) with hε
        have hε0 : 0 < ε := lt_min hxp hpos
        have hε1 : ε ≤ x i0 c0 j := min_le_left _ _
        have hε2 : ε ≤ η j τ - y j τ := min_le_right _ _
        set x' : U → C → V → ℝ := fun i c j' => x i c j' -
          (if i = i0 ∧ c = c0 ∧ j' = j then ε else 0) with hx'
        set y' : V → ℕ → ℝ := fun j' t => y j' t + (if j' = j ∧ t = τ then ε else 0) with hy'
        have hsumx : ∀ j' (g : U → C → ℝ), ∑ i ∈ batchSet I k, ∑ c, g i c * x' i c j' =
            ∑ i ∈ batchSet I k, ∑ c, g i c * x i c j' - (if j' = j then g i0 c0 * ε else 0) := by
          intro j' g
          simp only [x', mul_sub, Finset.sum_sub_distrib]
          congr 1
          rcases eq_or_ne j' j with rfl | hj
          · rw [if_pos rfl, Finset.sum_eq_single i0, Finset.sum_eq_single c0]
            · simp
            · intro c _ hc; simp [hc]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact absurd hi0S h
          · simp [hj]
        have hx'le : ∀ i c j', x' i c j' ≤ x i c j' := by
          intro i c j'; simp only [x']; split_ifs <;> linarith
        refine core x' y' z σ ε ⟨?_, ?_, hz0, ?_, hzb, ?_, hzsum, ?_, ?_⟩ hστ hε0 ?_ ?_
        · intro i c j'
          by_cases h : i = i0 ∧ c = c0 ∧ j' = j
          · obtain ⟨rfl, rfl, rfl⟩ := h
            simp [x']; linarith
          · simp only [x', h, if_false]; linarith [hx0 i c j']
        · intro j' t; simp only [y']; split_ifs <;> linarith [hy0 j' t]
        · intro i c j' hi
          have : i ≠ i0 := fun h => hi (h ▸ hi0)
          simp [x', this, hxb i c j' hi]
        · intro j'
          have h1 := hsumx j' (fun _ _ => 1)
          simp only [one_mul] at h1
          simp only [y']
          rw [h1, hybump ε j', if_congr (Iff.rfl) rfl rfl]
          have := hsum j'
          simp only [hτ, and_true]
          split_ifs <;> linarith
        · intro i c j' hi
          exact le_trans (hx'le i c j') (hxξ i c j' hi)
        · intro j' t ht
          have := hyη j' t ht
          simp only [y']
          by_cases h1 : j' = j ∧ t = τ
          · obtain ⟨rfl, rfl⟩ := h1
            simp; linarith
          · rw [if_neg h1]; linarith
        · intro j' t ht
          have ht' := Finset.mem_Icc.mp ht
          unfold levelH
          have h1 := hsumx j' (fun i c => if I.wgrid t ≤ I.price i c j' then 1 else 0)
          simp only [ite_mul, one_mul, zero_mul] at h1
          simp only [y']
          rw [h1, hybump ε j']
          rcases eq_or_ne j' j with rfl | hj
          · simp only [true_and, Finset.mem_Icc, if_true, hpσ, wle_iff t σ ht'.2 hσT.2]
            split_ifs <;> first | (exfalso; omega) | ring
          · simp [hj]
        · have hL1 : ∑ i ∈ batchSet I k, ∑ c, ∑ j', I.price i c j' * x' i c j' =
              ∑ i ∈ batchSet I k, ∑ c, ∑ j', I.price i c j' * x i c j' - I.price i0 c0 j * ε := by
            simp only [x', mul_sub, Finset.sum_sub_distrib]
            congr 1
            rw [Finset.sum_eq_single i0, Finset.sum_eq_single c0, Finset.sum_eq_single j]
            · simp
            · intro b _ hb; simp [hb]
            · simp
            · intro c _ hc; simp [hc]
            · simp
            · intro i _ hi; simp [hi]
            · intro h; exact absurd hi0S h
          simp only [y']
          rw [hL1, hL2bump, hpσ]
          ring
      simp only [not_exists, not_and, not_lt] at hb hc
      have htot : (∑ i ∈ batchSet I k, ∑ c, x i c j) + ∑ t ∈ Finset.Icc 1 I.T, y j t =
          levelH I k x y j τ := by
        unfold levelH
        congr 1
        · apply Finset.sum_congr rfl; intro i hi; apply Finset.sum_congr rfl; intro c _
          have hi' : I.batch i = k := by simpa [batchSet] using hi
          split_ifs with h
          · rfl
          · exact le_antisymm (hc i c hi' (not_le.mp h)) (hx0 i c j)
        · symm; apply Finset.sum_subset
          · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
          · intro t ht hnt
            have ht' := Finset.mem_Icc.mp ht
            have : t < τ := by
              by_contra h; exact hnt (Finset.mem_Icc.mpr ⟨by omega, ht'.2⟩)
            exact le_antisymm (hb t ht this) (hy0 j t)
      obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧
          ε ≤ 1 - ((∑ i ∈ batchSet I k, ∑ c, x i c j) + ∑ t ∈ Finset.Icc 1 I.T, y j t) ∧
          ε ≤ η j τ - y j τ :=
        ⟨min (1 - ((∑ i ∈ batchSet I k, ∑ c, x i c j) + ∑ t ∈ Finset.Icc 1 I.T, y j t))
          (η j τ - y j τ), lt_min (by linarith) hpos, min_le_left _ _, min_le_right _ _⟩
      set y' : V → ℕ → ℝ := fun j' t => y j' t + (if j' = j ∧ t = τ then ε else 0) with hy'
      refine core x y' z 0 ε ⟨hx0, ?_, hz0, hxb, hzb, ?_, hzsum, hxξ, ?_⟩ (by omega) hε0 ?_ ?_
      · intro j' t; simp only [y']; split_ifs <;> linarith [hy0 j' t]
      · intro j'
        simp only [y']
        rw [hybump ε j']
        have := hsum j'
        simp only [hτ, and_true]
        split_ifs with h
        · subst h; linarith
        · linarith
      · intro j' t ht
        have := hyη j' t ht
        simp only [y']
        by_cases h1 : j' = j ∧ t = τ
        · obtain ⟨rfl, rfl⟩ := h1
          simp; linarith
        · rw [if_neg h1]; linarith
      · intro j' t ht
        have ht' := Finset.mem_Icc.mp ht
        unfold levelH
        simp only [y']
        rw [hybump ε j']
        rcases eq_or_ne j' j with rfl | hj
        · simp only [true_and, Finset.mem_Icc]
          by_cases h : t ≤ τ
          · rw [if_pos ⟨h, hτT⟩, if_pos ⟨by omega, h⟩]; ring
          · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h h'.2)]; ring
        · rw [if_neg (fun h' => hj h'.1), if_neg (fun h' => hj h'.1)]; ring
      · simp only [y']
        rw [hL2bump, I.wgrid_zero]
        ring
