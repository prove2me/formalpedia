-- Prove2me | solution 1 for UnionShapley.proposition_12
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T09:16:26.786761+00:00
-- url     : https://prove2.me/submissions/0a14eafa-3928-4cb0-aa28-136bdcd7d65e

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 12. -/
theorem _root_.solution (φ : GroupValue)
    (hg : IsGroupWeakConsistentSemivalue φ) (hm : IsGeneralizedSemivalue φ) :
    ∃ ψ : PlayerValue, IsMergeExtension φ ψ := by
  obtain ⟨p, hp, hrep⟩ := hg
  obtain ⟨qfun, _, hgen⟩ := hm
  have hdiag : ∀ t q, 1 ≤ q → q ≤ t → p t q = p (t + 1) (q + 1) := by
    intro t q hq1 hqt
    let N : Finset ℕ := Finset.range (t + 1)
    let S : Finset ℕ := Finset.range (q + 1)
    let M : Finset ℕ := N.erase 0
    have hSN : S ⊆ N := fun x hx => Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    have h0N : 0 ∈ N := Finset.mem_range.mpr (by omega)
    have h0S : 0 ∈ S := Finset.mem_range.mpr (by omega)
    have h1S : 1 ∈ S := Finset.mem_range.mpr (by omega)
    have h1N : 1 ∈ N := Finset.mem_range.mpr (by omega)
    have h1M : 1 ∈ M := Finset.mem_erase.mpr ⟨by omega, h1N⟩
    have hSne : S.Nonempty := ⟨0, h0S⟩
    have hMne : M.Nonempty := ⟨1, h1M⟩
    let w : Game := ⟨fun Q => if Q = M then 1 else 0, by simp [(Finset.nonempty_iff_ne_empty.mp hMne).symm]⟩
    have hphi0 : φ N w S = 0 := by
      rw [hgen N w S hSN hSne]
      refine Finset.sum_eq_zero fun T hT => ?_
      have hTns : T ⊆ N \ S := Finset.mem_powerset.mp hT
      have h1 : T ∪ S ≠ M := fun hEq => by have : 0 ∈ M := hEq ▸ Finset.mem_union_right T h0S; exact Finset.notMem_erase 0 N this
      have h2 : T ≠ M := fun hEq => (Finset.mem_sdiff.mp (hTns (hEq.symm ▸ h1M))).2 h1S
      simp [w, h1, h2]
    have hdiv_w : ∀ A ∈ N.powerset, dividend w A = if A = M then 1 else if A = N then -1 else 0 := by
      intro A hA
      have hAN : A ⊆ N := Finset.mem_powerset.mp hA
      unfold dividend w; dsimp only
      by_cases hAM : A = M
      · subst hAM
        rw [if_pos rfl, Finset.sum_eq_single M]
        · simp
        · intro U _ hUM; simp [hUM]
        · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl M)) h
      · rw [if_neg hAM]
        by_cases hANeq : A = N
        · rw [hANeq, if_pos rfl, Finset.sum_eq_single M]
          · have hcard : N.card - M.card = 1 := by
              have := Finset.card_erase_add_one h0N
              dsimp [M]; omega
            rw [hcard]; simp
          · intro U _ hUM; simp [hUM]
          · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.erase_subset 0 N)) h
        · rw [if_neg hANeq]
          refine Finset.sum_eq_zero fun U hU => ?_
          have hUA : U ⊆ A := Finset.mem_powerset.mp hU
          have hUM : U ≠ M := by
            intro hEq; subst hEq
            by_cases h0A : 0 ∈ A
            · apply hANeq
              ext x; constructor
              · exact fun hx => hAN hx
              · intro hx
                by_cases hx0 : x = 0
                · exact hx0 ▸ h0A
                · exact hUA (Finset.mem_erase.mpr ⟨hx0, hx⟩)
            · apply hAM
              ext x; constructor
              · intro hx; exact Finset.mem_erase.mpr ⟨fun hEq => h0A (hEq ▸ hx), hAN hx⟩
              · exact fun hx => hUA hx
          simp [hUM]
    have hrep_w := hrep N w S hSN hSne
    rw [hphi0] at hrep_w
    have hMmem : M ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset 0 N), ⟨1, Finset.mem_inter.mpr ⟨h1S, h1M⟩⟩⟩
    have hNmem : N ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl N), ⟨0, Finset.mem_inter.mpr ⟨h0S, h0N⟩⟩⟩
    have hMNne : M ≠ N := fun hEq => by
      have : 0 ∈ M := hEq.symm ▸ h0N
      exact Finset.notMem_erase 0 N this
    have hpair_sub : ({M, N} : Finset (Finset ℕ)) ⊆ N.powerset.filter (fun T => (S ∩ T).Nonempty) := by
      intro A hA
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact hMmem
      · rw [Finset.mem_singleton.mp hA']; exact hNmem
    have hsum_w : ∑ A ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), p A.card (S ∩ A).card * dividend w A =
        p M.card (S ∩ M).card - p N.card (S ∩ N).card := by
      rw [← Finset.sum_subset hpair_sub]
      · rw [Finset.sum_pair hMNne,
            hdiv_w M (Finset.mem_filter.mp hMmem).1,
            hdiv_w N (Finset.mem_filter.mp hNmem).1,
            if_pos rfl, if_neg hMNne.symm, if_pos rfl]
        ring
      · intro A hA hnot
        have hAM : A ≠ M := fun h => hnot (by simp [h])
        have hAN : A ≠ N := fun h => hnot (by simp [h])
        rw [hdiv_w A (Finset.mem_filter.mp hA).1, if_neg hAM, if_neg hAN, mul_zero]
    rw [hsum_w] at hrep_w
    have hMcard : M.card = t := by
      dsimp [M, N]; rw [Finset.card_erase_of_mem h0N, Finset.card_range]; omega
    have hNcard : N.card = t + 1 := Finset.card_range (t + 1)
    have hSM : S ∩ M = S.erase 0 := by
      ext x; simp only [M, Finset.mem_inter, Finset.mem_erase]
      exact ⟨fun ⟨hxS, hne, _⟩ => ⟨hne, hxS⟩, fun ⟨hne, hxS⟩ => ⟨hxS, hne, hSN hxS⟩⟩
    have hSMcard : (S ∩ M).card = q := by
      rw [hSM, Finset.card_erase_of_mem h0S, Finset.card_range]; omega
    have hSNcard : (S ∩ N).card = q + 1 := by
      rw [Finset.inter_eq_left.mpr hSN, Finset.card_range]
    rw [hMcard, hSMcard, hNcard, hSNcard] at hrep_w
    linarith
  have hdiag_gen : ∀ k t, 1 ≤ t → p (t + k) (1 + k) = p t 1 := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      have hstep := hdiag (t + k) (1 + k) (by omega) (by omega)
      rw [← Nat.add_assoc, ← Nat.add_assoc, ← hstep]
      exact ih t ht
  have hp_red : ∀ t q, 1 ≤ q → q ≤ t → p t q = p (t - q + 1) 1 := by
    intro t q hq hqt
    have h1 := hdiag_gen (q - 1) (t - q + 1) (by omega)
    have ht1 : t - q + 1 + (q - 1) = t := by omega
    have hq1 : 1 + (q - 1) = q := by omega
    rw [ht1, hq1] at h1
    exact h1
  have hdiv_res : ∀ (M : Finset ℕ) (w : Game) (T : Finset ℕ), T ⊆ M →
      dividend (restrictGame M w) T = dividend w T := by
    intro M w T hTM
    unfold dividend restrictGame
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUM : U ⊆ M := (Finset.mem_powerset.mp hU).trans hTM
    simp [Finset.inter_eq_left.mpr hUM]
  have hlem24 : ∀ (N S : Finset ℕ) (v : Game) (hSN : S ⊆ N) (T : Finset ℕ) (hT : T ⊆ mergeCarrier N S),
      dividend (mergedGame N S v) T =
        if mergedPlayer N ∈ T then
          ∑ R ∈ S.powerset.filter Finset.Nonempty, dividend v (T.erase (mergedPlayer N) ∪ R)
        else dividend v T := by
    intro N S v hSN T hT
    have hpow0 : ∀ (A : Finset ℕ), A.Nonempty → ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
      intro A hA
      obtain ⟨a, ha⟩ := hA
      have hAeq : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
      have hnot : a ∉ A.erase a := Finset.notMem_erase a A
      rw [hAeq, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun R hR => ?_
          have haR : a ∉ R := fun h => hnot (Finset.mem_powerset.mp hR h)
          rw [Finset.card_insert_of_notMem haR, pow_succ]
          ring
        · intro R₁ hR₁ R₂ hR₂ hEq
          have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
          have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro R hR1 hR2
        rw [Finset.mem_image] at hR2
        obtain ⟨R', _, rfl⟩ := hR2
        exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
    have hmob : ∀ (Q : Finset ℕ), ∑ W ∈ Q.powerset, dividend v W = v Q := by
      intro Q
      unfold dividend
      have hswap : ∑ W ∈ Q.powerset, ∑ U ∈ W.powerset, (-1 : ℝ) ^ (W.card - U.card) * v U =
          ∑ U ∈ Q.powerset, (∑ W ∈ Q.powerset.filter (fun W => U ⊆ W), (-1 : ℝ) ^ (W.card - U.card)) * v U := by
        simp_rw [Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun W hW => ?_
        rw [Finset.mem_powerset] at hW
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hUW => ⟨hUW.trans hW, hUW⟩, fun h => h.2⟩
      rw [hswap, Finset.sum_eq_single Q]
      · have hfilt : Q.powerset.filter (fun W => Q ⊆ W) = {Q} := by
          ext W; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
        rw [hfilt]; simp
      · intro U hU hUQ
        rw [Finset.mem_powerset] at hU
        have hbij : ∑ W ∈ Q.powerset.filter (fun W => U ⊆ W), (-1 : ℝ) ^ (W.card - U.card) =
            ∑ R ∈ (Q \ U).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun W _ => W \ U) ?_ ?_ ?_ ?_
          · intro W hW
            rw [Finset.mem_filter, Finset.mem_powerset] at hW
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff hW.1 Finset.Subset.rfl
          · intro W₁ hW₁ W₂ hW₂ hEq
            rw [Finset.mem_filter] at hW₁ hW₂
            rw [← Finset.sdiff_union_of_subset hW₁.2, ← Finset.sdiff_union_of_subset hW₂.2, hEq]
          · intro R hR
            rw [Finset.mem_powerset] at hR
            refine ⟨R ∪ U, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hU, Finset.subset_union_right⟩
            · exact Finset.union_sdiff_cancel_right (Finset.sdiff_disjoint.mono_left hR)
          · intro W hW
            rw [Finset.mem_filter] at hW
            rw [Finset.card_sdiff_of_subset hW.2]
        rw [hbij]
        have hne : (Q \ U).Nonempty := by
          rw [Finset.sdiff_nonempty]; intro hQU; exact hUQ (Finset.Subset.antisymm hU hQU)
        rw [hpow0 (Q \ U) hne, zero_mul]
      · intro hQmem
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hQmem
    have hmob_inv : ∀ (h : Finset ℕ → ℝ) (A : Finset ℕ),
        ∑ U ∈ A.powerset, (-1 : ℝ) ^ (A.card - U.card) * (∑ W ∈ U.powerset, h W) = h A := by
      intro h A
      have hswap : ∑ U ∈ A.powerset, (-1 : ℝ) ^ (A.card - U.card) * (∑ W ∈ U.powerset, h W) =
          ∑ W ∈ A.powerset, (∑ U ∈ A.powerset.filter (fun U => W ⊆ U), (-1 : ℝ) ^ (A.card - U.card)) * h W := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U hU => ?_
        rw [Finset.mem_powerset] at hU
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext W; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hWU => ⟨hWU.trans hU, hWU⟩, fun h => h.2⟩
      rw [hswap, Finset.sum_eq_single A]
      · have hfilt : A.powerset.filter (fun U => A ⊆ U) = {A} := by
          ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
        rw [hfilt]; simp
      · intro W hW hWA
        rw [Finset.mem_powerset] at hW
        have hbij : ∑ U ∈ A.powerset.filter (fun U => W ⊆ U), (-1 : ℝ) ^ (A.card - U.card) =
            ∑ R ∈ (A \ W).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun U _ => A \ U) ?_ ?_ ?_ ?_
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff Finset.Subset.rfl hU.2
          · intro U₁ hU₁ U₂ hU₂ hEq
            rw [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
            rw [← Finset.sdiff_sdiff_eq_self hU₁.1, ← Finset.sdiff_sdiff_eq_self hU₂.1, hEq]
          · intro R hR
            rw [Finset.mem_powerset] at hR
            refine ⟨A \ R, ?_, Finset.sdiff_sdiff_eq_self (hR.trans Finset.sdiff_subset)⟩
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.sdiff_subset, fun x hx => ?_⟩
            rw [Finset.mem_sdiff]
            refine ⟨hW hx, fun hxR => (Finset.mem_sdiff.mp (hR hxR)).2 hx⟩
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.card_sdiff_of_subset hU.1]
        rw [hbij]
        have hne : (A \ W).Nonempty := by
          rw [Finset.sdiff_nonempty]; intro hAW; exact hWA (Finset.Subset.antisymm hW hAW)
        rw [hpow0 (A \ W) hne, zero_mul]
      · intro hAmem
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hAmem
    split_ifs with hpT
    · set p := mergedPlayer N
      set T₀ := T.erase p
      have hpT₀ : p ∉ T₀ := Finset.notMem_erase p T
      have hTeq : T = insert p T₀ := (Finset.insert_erase hpT).symm
      have hT₀sub : T₀ ⊆ N \ S := by
        intro x hx
        have hxT : x ∈ T := Finset.mem_of_mem_erase hx
        have hxp : x ≠ p := Finset.ne_of_mem_erase hx
        have hxmc : x ∈ insert p (N \ S) := hT hxT
        exact (Finset.mem_insert.mp hxmc).resolve_left hxp
      have hdisjT₀ : Disjoint T₀ S := Finset.sdiff_disjoint.mono_left hT₀sub
      unfold dividend mergedGame
      dsimp only
      have hsplit : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v (unmergeCoalition N S U) =
          ∑ U ∈ T₀.powerset, (-1 : ℝ) ^ (T₀.card - U.card) * (v (U ∪ S) - v U) := by
        rw [hTeq, Finset.powerset_insert, Finset.sum_union]
        · rw [Finset.sum_image]
          · rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun U hU => ?_
            have hpU : p ∉ U := fun h => hpT₀ (Finset.mem_powerset.mp hU h)
            have hcardT : (insert p T₀).card = T₀.card + 1 := Finset.card_insert_of_notMem hpT₀
            have hcardU : (insert p U).card = U.card + 1 := Finset.card_insert_of_notMem hpU
            have hle : U.card ≤ T₀.card := Finset.card_le_card (Finset.mem_powerset.mp hU)
            have hsub1 : T₀.card + 1 - U.card = (T₀.card - U.card) + 1 := by omega
            have hsub2 : T₀.card + 1 - (U.card + 1) = T₀.card - U.card := by omega
            have hun1 : unmergeCoalition N S U = U := by unfold unmergeCoalition; exact if_neg hpU
            have hun2 : unmergeCoalition N S (insert p U) = U ∪ S := by
              unfold unmergeCoalition; rw [if_pos (Finset.mem_insert_self p U), Finset.erase_insert hpU]
            rw [hcardT, hcardU, hsub1, hsub2, hun1, hun2, pow_succ]
            ring
          · intro U₁ hU₁ U₂ hU₂ hEq
            have h1 : p ∉ U₁ := fun h => hpT₀ (Finset.mem_powerset.mp hU₁ h)
            have h2 : p ∉ U₂ := fun h => hpT₀ (Finset.mem_powerset.mp hU₂ h)
            have := congrArg (fun X => X.erase p) hEq
            simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
        · rw [Finset.disjoint_left]
          intro U hU1 hU2
          rw [Finset.mem_image] at hU2
          obtain ⟨U', _, rfl⟩ := hU2
          exact hpT₀ (Finset.mem_powerset.mp hU1 (Finset.mem_insert_self p U'))
      rw [hsplit]
      have hdiff : ∀ U ∈ T₀.powerset,
          v (U ∪ S) - v U = ∑ R ∈ S.powerset.filter Finset.Nonempty, ∑ A ∈ U.powerset, dividend v (A ∪ R) := by
        intro U hU
        have hdisjUS : Disjoint U S := hdisjT₀.mono_left (Finset.mem_powerset.mp hU)
        rw [← hmob (U ∪ S), ← hmob U]
        have hprod : ∑ R ∈ S.powerset.filter Finset.Nonempty, ∑ A ∈ U.powerset, dividend v (A ∪ R) =
            ∑ W ∈ (U ∪ S).powerset.filter (fun W => (S ∩ W).Nonempty), dividend v W := by
          rw [← Finset.sum_product']
          refine Finset.sum_bij (fun x _ => x.2 ∪ x.1) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hx
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.union_subset_union hx.2 hx.1.1, ?_⟩
            obtain ⟨r, hr⟩ := hx.1.2
            exact ⟨r, Finset.mem_inter.mpr ⟨hx.1.1 hr, Finset.mem_union_right _ hr⟩⟩
          · intro x₁ hx₁ x₂ hx₂ hEq
            rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hx₁ hx₂
            have h1 : x₁.2 = x₂.2 := by
              have := congrArg (fun W => W ∩ U) hEq
              have hA1 : (x₁.2 ∪ x₁.1) ∩ U = x₁.2 := by
                rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx₁.2,
                    Finset.disjoint_iff_inter_eq_empty.mp (hdisjUS.symm.mono_left hx₁.1.1), Finset.union_empty]
              have hA2 : (x₂.2 ∪ x₂.1) ∩ U = x₂.2 := by
                rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hx₂.2,
                    Finset.disjoint_iff_inter_eq_empty.mp (hdisjUS.symm.mono_left hx₂.1.1), Finset.union_empty]
              rw [hA1, hA2] at this; exact this
            have h2 : x₁.1 = x₂.1 := by
              have := congrArg (fun W => W ∩ S) hEq
              have hR1 : (x₁.2 ∪ x₁.1) ∩ S = x₁.1 := by
                rw [Finset.union_inter_distrib_right,
                    Finset.disjoint_iff_inter_eq_empty.mp (hdisjUS.mono_left hx₁.2),
                    Finset.inter_eq_left.mpr hx₁.1.1, Finset.empty_union]
              have hR2 : (x₂.2 ∪ x₂.1) ∩ S = x₂.1 := by
                rw [Finset.union_inter_distrib_right,
                    Finset.disjoint_iff_inter_eq_empty.mp (hdisjUS.mono_left hx₂.2),
                    Finset.inter_eq_left.mpr hx₂.1.1, Finset.empty_union]
              rw [hR1, hR2] at this; exact this
            exact Prod.ext h2 h1
          · intro W hW
            rw [Finset.mem_filter, Finset.mem_powerset] at hW
            refine ⟨(W ∩ S, W ∩ U), ?_, ?_⟩
            · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
              refine ⟨⟨Finset.inter_subset_right, ?_⟩, Finset.inter_subset_right⟩
              simpa [Finset.inter_comm] using hW.2
            · rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hW.1]
          · intro _ _; rfl
        rw [hprod]
        have hpart : (U ∪ S).powerset = ((U ∪ S).powerset.filter (fun W => (S ∩ W).Nonempty)) ∪ U.powerset := by
          ext W
          simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro hW
            by_cases hSW : (S ∩ W).Nonempty
            · exact Or.inl ⟨hW, hSW⟩
            · right
              intro x hxW
              have hxUS := hW hxW
              rw [Finset.mem_union] at hxUS
              refine hxUS.resolve_right fun hxS => hSW ⟨x, Finset.mem_inter.mpr ⟨hxS, hxW⟩⟩
          · rintro (⟨hW, _⟩ | hWU)
            · exact hW
            · exact hWU.trans Finset.subset_union_left
        have hdisjP : Disjoint ((U ∪ S).powerset.filter (fun W => (S ∩ W).Nonempty)) U.powerset := by
          rw [Finset.disjoint_left]
          intro W h1 h2
          rw [Finset.mem_filter] at h1
          rw [Finset.mem_powerset] at h2
          obtain ⟨x, hx⟩ := h1.2
          rw [Finset.mem_inter] at hx
          exact Finset.disjoint_left.mp hdisjUS (h2 hx.2) hx.1
        conv_lhs => rw [hpart, Finset.sum_union hdisjP]
        ring
      rw [Finset.sum_congr rfl (fun U hU => by rw [hdiff U hU])]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp_rw [← Finset.mul_sum]
      exact hmob_inv (fun A => dividend v (A ∪ R)) T₀
    · unfold dividend mergedGame
      dsimp only
      refine Finset.sum_congr rfl fun U hU => ?_
      have hpU : mergedPlayer N ∉ U := fun h => hpT (Finset.mem_powerset.mp hU h)
      simp [unmergeCoalition, hpU]
  refine ⟨PlayerValue.ofFormula (fun M w i => ∑ T ∈ M.powerset.filter (fun T => i ∈ T), p T.card 1 * dividend w T), ?_⟩
  intro N v S hSN hSne
  rw [hrep N v S hSN hSne]
  unfold PlayerValue.ofFormula
  dsimp only
  set mp := mergedPlayer N
  have hmp_not : mp ∉ N := by
    intro hmem
    have hle : mp ≤ N.sup id := Finset.le_sup (f := id) hmem
    dsimp [mp, mergedPlayer] at hle
    omega
  have hstep1 : ∑ T ∈ (mergeCarrier N S).powerset.filter (fun T => mp ∈ T),
      p T.card 1 * dividend (restrictGame (mergeCarrier N S) (mergedGame N S v)) T =
      ∑ T ∈ (mergeCarrier N S).powerset.filter (fun T => mp ∈ T),
        ∑ R ∈ S.powerset.filter Finset.Nonempty, p T.card 1 * dividend v (T.erase mp ∪ R) := by
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [hdiv_res _ _ T hT.1, hlem24 N S v hSN T hT.1, if_pos hT.2, Finset.mul_sum]
  rw [hstep1, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => x.1.erase mp ∪ x.2) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset] at hx
    rw [Finset.mem_filter, Finset.mem_powerset]
    have hT0 : x.1.erase mp ⊆ N \ S := by
      intro a ha
      have haT := Finset.mem_of_mem_erase ha
      have hane := Finset.ne_of_mem_erase ha
      exact (Finset.mem_insert.mp (hx.1.1 haT)).resolve_left hane
    refine ⟨Finset.union_subset (hT0.trans Finset.sdiff_subset) (hx.2.1.trans hSN), ?_⟩
    obtain ⟨r, hr⟩ := hx.2.2
    exact ⟨r, Finset.mem_inter.mpr ⟨hx.2.1 hr, Finset.mem_union_right _ hr⟩⟩
  · intro x₁ hx₁ x₂ hx₂ hEq
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset] at hx₁ hx₂
    have hT01 : x₁.1.erase mp ⊆ N \ S := fun a ha =>
      (Finset.mem_insert.mp (hx₁.1.1 (Finset.mem_of_mem_erase ha))).resolve_left (Finset.ne_of_mem_erase ha)
    have hT02 : x₂.1.erase mp ⊆ N \ S := fun a ha =>
      (Finset.mem_insert.mp (hx₂.1.1 (Finset.mem_of_mem_erase ha))).resolve_left (Finset.ne_of_mem_erase ha)
    have hdisj1 : Disjoint (x₁.1.erase mp) S := Finset.sdiff_disjoint.mono_left hT01
    have hdisj2 : Disjoint (x₂.1.erase mp) S := Finset.sdiff_disjoint.mono_left hT02
    have hR : x₁.2 = x₂.2 := by
      have := congrArg (fun W => W ∩ S) hEq
      have h1 : (x₁.1.erase mp ∪ x₁.2) ∩ S = x₁.2 := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj1,
            Finset.inter_eq_left.mpr hx₁.2.1, Finset.empty_union]
      have h2 : (x₂.1.erase mp ∪ x₂.2) ∩ S = x₂.2 := by
        rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hdisj2,
            Finset.inter_eq_left.mpr hx₂.2.1, Finset.empty_union]
      rw [h1, h2] at this; exact this
    have hT0eq : x₁.1.erase mp = x₂.1.erase mp := by
      have := congrArg (fun W => W \ S) hEq
      have h1 : (x₁.1.erase mp ∪ x₁.2) \ S = x₁.1.erase mp := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj1,
            Finset.sdiff_eq_empty_iff_subset.mpr hx₁.2.1, Finset.union_empty]
      have h2 : (x₂.1.erase mp ∪ x₂.2) \ S = x₂.1.erase mp := by
        rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hdisj2,
            Finset.sdiff_eq_empty_iff_subset.mpr hx₂.2.1, Finset.union_empty]
      rw [h1, h2] at this; exact this
    have hT : x₁.1 = x₂.1 := by
      rw [← Finset.insert_erase hx₁.1.2, ← Finset.insert_erase hx₂.1.2, hT0eq]
    exact Prod.ext hT hR
  · intro W hW
    rw [Finset.mem_filter, Finset.mem_powerset] at hW
    have hmpW : mp ∉ W \ S := fun h => hmp_not (hW.1 (Finset.mem_sdiff.mp h).1)
    refine ⟨(insert mp (W \ S), S ∩ W), ?_, ?_⟩
    · rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨⟨Finset.insert_subset_insert mp (Finset.sdiff_subset_sdiff hW.1 Finset.Subset.rfl),
              Finset.mem_insert_self mp _⟩, Finset.inter_subset_left, hW.2⟩
    · rw [Finset.erase_insert hmpW]
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      by_cases haS : a ∈ S <;> tauto
  · intro x hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset] at hx
    have hT0 : x.1.erase mp ⊆ N \ S := fun a ha =>
      (Finset.mem_insert.mp (hx.1.1 (Finset.mem_of_mem_erase ha))).resolve_left (Finset.ne_of_mem_erase ha)
    have hdisj : Disjoint (x.1.erase mp) x.2 := (Finset.sdiff_disjoint.mono_left hT0).mono_right hx.2.1
    have hcardW : (x.1.erase mp ∪ x.2).card = (x.1.erase mp).card + x.2.card := Finset.card_union_of_disjoint hdisj
    have hinter : S ∩ (x.1.erase mp ∪ x.2) = x.2 := by
      rw [Finset.inter_union_distrib_left,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.sdiff_disjoint.mono_left hT0).symm,
          Finset.empty_union, Finset.inter_eq_right.mpr hx.2.1]
    have hcardT : x.1.card = (x.1.erase mp).card + 1 := by
      have := Finset.card_erase_add_one hx.1.2
      omega
    have hposR : 1 ≤ x.2.card := Finset.card_pos.mpr hx.2.2
    rw [hinter, hp_red (x.1.erase mp ∪ x.2).card x.2.card hposR (by omega)]
    have harg : (x.1.erase mp ∪ x.2).card - x.2.card + 1 = x.1.card := by omega
    rw [harg]

end UnionShapley

