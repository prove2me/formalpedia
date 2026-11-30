-- Prove2me | solution 1 for FacilityIncompatibilities.UniformMatroid.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:15:17.990572+00:00
-- url     : https://prove2.me/submissions/bc7d0e19-e4b1-4770-8745-2742449b5408

import Mathlib
import Definitions.hex_f9.hex_37.Def_FacilityIncompatibilities_UniformMatroid_Compression

open FacilityIncompatibilities.UniformMatroid

namespace MS1L13

theorem distinct_case {C F : Type*} [DecidableEq F] (I : Instance C F)
    (O S : Finset F) (μ : F → F) (hμ : I.IsMinInjection O S μ)
    (k : ℕ) (x : ℕ → F) (hx : ∀ r ≤ k, x r ∈ O) (hinj : ∀ r ≤ k, ∀ s ≤ k, x r = x s → r = s)
    (v : F) (hvS : v ∈ S) (hv : ∀ o ∈ O, o ≠ x k → μ o ≠ v) :
    ∑ r ∈ Finset.range (k+1), I.fdist (x r) (μ (x r)) ≤
      I.fdist (x 0) v + ∑ r ∈ Finset.range k, I.fdist (x (r+1)) (μ (x r)) := by
  classical
  let g : ℕ → F := fun r => if r = 0 then v else μ (x (r-1))
  let μ' : F → F := fun o => if h : ∃ r, r ≤ k ∧ x r = o then g (Nat.find h) else μ o
  have hμ'x : ∀ r ≤ k, μ' (x r) = g r := by
    intro r hr
    have h : ∃ r', r' ≤ k ∧ x r' = x r := ⟨r, hr, rfl⟩
    simp only [μ', dif_pos h]
    congr 1
    have := Nat.find_spec h
    exact hinj _ this.1 _ hr this.2
  have hμ'out : ∀ o, (¬ ∃ r, r ≤ k ∧ x r = o) → μ' o = μ o := by
    intro o h; simp only [μ', dif_neg h]
  have hxk : ∀ r < k, x r ≠ x k := by
    intro r hr h; have := hinj r (by omega) k le_rfl h; omega
  have hmaps : ∀ o ∈ O, μ' o ∈ S := by
    intro o ho
    by_cases h : ∃ r, r ≤ k ∧ x r = o
    · obtain ⟨r, hr, rfl⟩ := h
      rw [hμ'x r hr]
      simp only [g]; split_ifs with h0
      · exact hvS
      · exact hμ.1 _ (hx _ (by omega))
    · rw [hμ'out o h]; exact hμ.1 o ho
  have claim : ∀ o1 ∈ O, ∀ o2 ∈ O, μ' o1 = μ' o2 → (∃ r, r ≤ k ∧ x r = o1) → o1 = o2 := by
    intro o1 ho1 o2 ho2 heq h1
    obtain ⟨r1, hr1, rfl⟩ := h1
    rw [hμ'x r1 hr1] at heq
    by_cases h2 : ∃ r, r ≤ k ∧ x r = o2
    · obtain ⟨r2, hr2, rfl⟩ := h2
      rw [hμ'x r2 hr2] at heq
      simp only [g] at heq
      by_cases a1 : r1 = 0 <;> by_cases a2 : r2 = 0
      · subst a1; subst a2; rfl
      · rw [if_pos a1, if_neg a2] at heq
        exact absurd heq.symm (hv _ (hx _ (by omega)) (hxk _ (by omega)))
      · rw [if_neg a1, if_pos a2] at heq
        exact absurd heq (hv _ (hx _ (by omega)) (hxk _ (by omega)))
      · rw [if_neg a1, if_neg a2] at heq
        have := hμ.2.1 (hx _ (by omega)) (hx _ (by omega)) heq
        have := hinj _ (by omega) _ (by omega) this
        congr 1; omega
    · rw [hμ'out o2 h2] at heq
      simp only [g] at heq
      by_cases a1 : r1 = 0
      · rw [if_pos a1] at heq
        refine absurd heq.symm (hv _ ho2 ?_)
        intro h; exact h2 ⟨k, le_rfl, h.symm⟩
      · rw [if_neg a1] at heq
        have := hμ.2.1 (hx _ (by omega)) ho2 heq
        exact absurd ⟨r1 - 1, by omega, this⟩ h2
  have hinjOn : Set.InjOn μ' (O : Set F) := by
    intro o1 ho1 o2 ho2 heq
    by_cases h1 : ∃ r, r ≤ k ∧ x r = o1
    · exact claim o1 ho1 o2 ho2 heq h1
    by_cases h2 : ∃ r, r ≤ k ∧ x r = o2
    · exact (claim o2 ho2 o1 ho1 heq.symm h2).symm
    rw [hμ'out _ h1, hμ'out _ h2] at heq
    exact hμ.2.1 ho1 ho2 heq
  have hmin := hμ.2.2 μ' hmaps hinjOn
  set T := (Finset.range (k+1)).image x with hT
  have hTO : T ⊆ O := by
    intro o ho
    simp only [hT, Finset.mem_image, Finset.mem_range] at ho
    obtain ⟨r, hr, rfl⟩ := ho; exact hx r (by omega)
  have hxinj : Set.InjOn x (Finset.range (k+1) : Set ℕ) := by
    intro r hr s hs h
    simp only [Finset.coe_range, Set.mem_Iio] at hr hs
    exact hinj r (by omega) s (by omega) h
  have hsplit : ∀ φ : F → ℝ, ∑ o ∈ O, φ o =
      ∑ o ∈ O \ T, φ o + ∑ r ∈ Finset.range (k+1), φ (x r) := by
    intro φ
    rw [← Finset.sum_sdiff hTO, hT, Finset.sum_image hxinj]
  have hout : ∀ o ∈ O \ T, μ' o = μ o := by
    intro o ho
    apply hμ'out
    rintro ⟨r, hr, rfl⟩
    simp only [Finset.mem_sdiff, hT, Finset.mem_image, Finset.mem_range, not_exists, not_and] at ho
    exact ho.2 r (by omega) rfl
  rw [hsplit (fun o => I.fdist o (μ o)), hsplit (fun o => I.fdist o (μ' o))] at hmin
  have e1 : ∑ o ∈ O \ T, I.fdist o (μ' o) = ∑ o ∈ O \ T, I.fdist o (μ o) :=
    Finset.sum_congr rfl (fun o ho => by rw [hout o ho])
  have e2 : ∑ r ∈ Finset.range (k+1), I.fdist (x r) (μ' (x r)) =
      I.fdist (x 0) v + ∑ r ∈ Finset.range k, I.fdist (x (r+1)) (μ (x r)) := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    · rw [hμ'x 0 (by omega)]; simp [g]
    · apply Finset.sum_congr rfl
      intro r hr
      simp only [Finset.mem_range] at hr
      rw [hμ'x (r+1) (by omega)]
      simp [g]
  linarith

theorem split3 (f : ℕ → ℝ) (a b c N : ℕ) (h : N = a + b + c) :
    ∑ r ∈ Finset.range N, f r = ∑ r ∈ Finset.range a, f r + ∑ r ∈ Finset.range b, f (a + r) +
      ∑ r ∈ Finset.range c, f (a + b + r) := by
  subst h; rw [Finset.sum_range_add, Finset.sum_range_add]

theorem split2 (f : ℕ → ℝ) (a c N : ℕ) (h : N = a + c) :
    ∑ r ∈ Finset.range N, f r = ∑ r ∈ Finset.range a, f r + ∑ r ∈ Finset.range c, f (a + r) := by
  subst h; rw [Finset.sum_range_add]

theorem main {C F : Type*} [DecidableEq F] (I : Instance C F)
    (O S : Finset F) (μ : F → F) (hμ : I.IsMinInjection O S μ)
    (t : F) (htS : t ∈ S) (htμ : t ∉ O.image μ) :
    ∀ ℓ : ℕ, ∀ o : ℕ → F, (∀ r ≤ ℓ, o r ∈ O) →
    ∑ r ∈ Finset.range (ℓ + 1), I.fdist (o r) (μ (o r)) ≤
      I.fdist (o 0) t + ∑ r ∈ Finset.range ℓ, I.fdist (o (r+1)) (μ (o r)) := by
  classical
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
  intro o ho
  by_cases hrep : ∃ j, j ≤ ℓ ∧ ∃ i < j, o i = o j
  · let j := Nat.find hrep
    have hj : j ≤ ℓ ∧ ∃ i < j, o i = o j := Nat.find_spec hrep
    have hjmin : ∀ j' < j, ¬ (j' ≤ ℓ ∧ ∃ i < j', o i = o j') := fun j' h => Nat.find_min hrep h
    obtain ⟨hjl, i, hij, hoij⟩ := hj
    -- cycle
    let k := j - i - 1
    let x : ℕ → F := fun r => o (i + r)
    have hcyc := distinct_case I O S μ hμ k x (fun r hr => ho _ (by omega))
      (by
        intro r hr s hs h
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h' | h'
        · exact hjmin (i + s) (by omega) ⟨by omega, i + r, by omega, h⟩
        · exact hjmin (i + r) (by omega) ⟨by omega, i + s, by omega, h.symm⟩)
      (μ (x k)) (hμ.1 _ (ho _ (by omega)))
      (fun o' ho' hne h => hne (hμ.2.1 ho' (ho _ (by omega)) h))
    have hk1 : k + 1 = j - i := by omega
    -- shortened sequence
    let ℓ' := ℓ - (j - i)
    let o' : ℕ → F := fun r => if r < i then o r else o (r + (j - i))
    have hl' : ℓ' < ℓ := by omega
    have hIH := ih ℓ' hl' o' (by
      intro r hr; simp only [o']; split_ifs <;> exact ho _ (by omega))
    have ho'a : ∀ r, o' (i + r) = o (j + r) := by
      intro r; simp only [o', show ¬ (i + r < i) by omega, if_false]; congr 1; omega
    have ho'b : ∀ r < i, o' r = o r := by intro r hr; simp [o', hr]
    have ho'c : ∀ r < i, o' (r + 1) = o (r + 1) := by
      intro r hr
      by_cases h : r + 1 < i
      · simp [o', h]
      · have : r + 1 = i := by omega
        have h0 := ho'a 0; simp only [Nat.add_zero] at h0
        rw [this, h0, hoij]
    have ho'0 : o' 0 = o 0 := by
      by_cases h : 0 < i
      · exact ho'b 0 h
      · have : i = 0 := by omega
        have h0 := ho'a 0; simp only [Nat.add_zero] at h0
        rw [show (0:ℕ) = i by omega, h0, ← hoij]
    -- decompose sums
    have dA : ∑ r ∈ Finset.range (ℓ + 1), I.fdist (o r) (μ (o r)) =
        ∑ r ∈ Finset.range i, I.fdist (o r) (μ (o r)) +
        ∑ r ∈ Finset.range (j - i), I.fdist (o (i + r)) (μ (o (i + r))) +
        ∑ r ∈ Finset.range (ℓ + 1 - j), I.fdist (o (j + r)) (μ (o (j + r))) := by
      rw [split3 (fun r => I.fdist (o r) (μ (o r))) i (j - i) (ℓ + 1 - j) (ℓ + 1) (by omega)]
      congr 1
      apply Finset.sum_congr rfl; intro r _; rw [show i + (j - i) + r = j + r by omega]
    have dA' : ∑ r ∈ Finset.range (ℓ' + 1), I.fdist (o' r) (μ (o' r)) =
        ∑ r ∈ Finset.range i, I.fdist (o r) (μ (o r)) +
        ∑ r ∈ Finset.range (ℓ + 1 - j), I.fdist (o (j + r)) (μ (o (j + r))) := by
      rw [split2 (fun r => I.fdist (o' r) (μ (o' r))) i (ℓ + 1 - j) (ℓ' + 1) (by omega)]
      congr 1
      · apply Finset.sum_congr rfl; intro r hr; rw [ho'b r (Finset.mem_range.1 hr)]
      · apply Finset.sum_congr rfl; intro r _; rw [ho'a r]
    have dB : ∑ r ∈ Finset.range ℓ, I.fdist (o (r+1)) (μ (o r)) =
        ∑ r ∈ Finset.range i, I.fdist (o (r+1)) (μ (o r)) +
        ∑ r ∈ Finset.range (j - i), I.fdist (o (i + r + 1)) (μ (o (i + r))) +
        ∑ r ∈ Finset.range (ℓ - j), I.fdist (o (j + r + 1)) (μ (o (j + r))) := by
      rw [split3 (fun r => I.fdist (o (r+1)) (μ (o r))) i (j - i) (ℓ - j) ℓ (by omega)]
      congr 1
      apply Finset.sum_congr rfl; intro r _; rw [show i + (j - i) + r = j + r by omega]
    have dB' : ∑ r ∈ Finset.range ℓ', I.fdist (o' (r+1)) (μ (o' r)) =
        ∑ r ∈ Finset.range i, I.fdist (o (r+1)) (μ (o r)) +
        ∑ r ∈ Finset.range (ℓ - j), I.fdist (o (j + r + 1)) (μ (o (j + r))) := by
      rw [split2 (fun r => I.fdist (o' (r+1)) (μ (o' r))) i (ℓ - j) ℓ' (by omega)]
      congr 1
      · apply Finset.sum_congr rfl; intro r hr
        rw [ho'b r (Finset.mem_range.1 hr), ho'c r (Finset.mem_range.1 hr)]
      · apply Finset.sum_congr rfl; intro r _
        rw [ho'a r, show i + r + 1 = i + (r + 1) by omega, ho'a (r+1)]; rfl
    have dC : ∑ r ∈ Finset.range (j - i), I.fdist (o (i + r + 1)) (μ (o (i + r))) =
        ∑ r ∈ Finset.range k, I.fdist (x (r+1)) (μ (x r)) + I.fdist (x 0) (μ (x k)) := by
      rw [← hk1, Finset.sum_range_succ]
      congr 1
      simp only [x, Nat.add_zero]
      rw [show i + k + 1 = j by omega, ← hoij]
    have dD : ∑ r ∈ Finset.range (k + 1), I.fdist (x r) (μ (x r)) =
        ∑ r ∈ Finset.range (j - i), I.fdist (o (i + r)) (μ (o (i + r))) := by rw [hk1]
    rw [ho'0] at hIH
    rw [dA', dB'] at hIH
    rw [dA, dB]
    rw [dD] at hcyc
    rw [dC]
    linarith
  · push Not at hrep
    have := distinct_case I O S μ hμ ℓ o ho
      (by
        intro r hr s hs h
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h' | h'
        · exact hrep s hs r h' h
        · exact hrep r hr s h' h.symm)
      t htS (by
        intro o' ho' _ h
        exact htμ (Finset.mem_image.2 ⟨o', ho', h⟩))
    exact this

end MS1L13

theorem solution {C F : Type*} [DecidableEq F] (I : Instance C F) (hI : I.Valid)
    (O S : Finset F) (μ : F → F) (hμ : I.IsMinInjection O S μ)
    (t : F) (htS : t ∈ S) (htμ : t ∉ O.image μ) (ℓ : ℕ) (o : ℕ → F) (ho : ∀ r ≤ ℓ, o r ∈ O) :
    ∑ r ∈ Finset.range (ℓ + 1), I.fdist (o r) (μ (o r)) ≤
      I.fdist (o 0) t + ∑ r ∈ Finset.Icc 1 ℓ, I.fdist (o r) (μ (o (r - 1))) := by
  have h := MS1L13.main I O S μ hμ t htS htμ ℓ o ho
  have e : ∑ r ∈ Finset.Icc 1 ℓ, I.fdist (o r) (μ (o (r - 1))) =
      ∑ r ∈ Finset.range ℓ, I.fdist (o (r+1)) (μ (o r)) := by
    rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr (by congr 1) 
    intro r _
    simp only [Nat.add_sub_cancel_left, Nat.zero_add]
    rw [add_comm 1 r]
  rw [e]; exact h
