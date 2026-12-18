-- Prove2me | solution 1 for UnionShapley.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T09:15:27.579199+00:00
-- url     : https://prove2.me/submissions/4ca41fd7-5703-41e0-a7b8-32835a6858e0

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Corollary 1. -/
theorem _root_.solution :
    UniqueValue mergeShapley (fun φ =>
      ExtendsPlayerValue φ shapleyValue ∧ GroupLinearity φ ∧ GroupSymmetry φ ∧
      GroupDummyPlayer φ ∧ GroupNullOut φ ∧ DummyCoalitionAxiom φ) := by
  have hdiv_res : ∀ (M T : Finset ℕ) (v : Game), T ⊆ M →
      dividend (restrictGame M v) T = dividend v T := by
    intro M T v hTM
    unfold dividend restrictGame
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUM : U ⊆ M := (Finset.mem_powerset.mp hU).trans hTM
    simp [Finset.inter_eq_left.mpr hUM]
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
  have hmob : ∀ (v : Game) (Q : Finset ℕ),
      ∑ T ∈ Q.powerset, dividend v T = v Q := by
    intro v Q
    unfold dividend
    have hswap : ∑ T ∈ Q.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U =
        ∑ U ∈ Q.powerset, (∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * v U := by
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun hUT => ⟨hUT.trans hT, hUT⟩, fun h => h.2⟩
    rw [hswap, Finset.sum_eq_single Q]
    · have hfilt : Q.powerset.filter (fun T => Q ⊆ T) = {Q} := by
        ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
      rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul]
    · intro U hUQ hne
      have hUsub : U ⊆ Q := Finset.mem_powerset.mp hUQ
      have hne' : (Q \ U).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        exact hne (Finset.Subset.antisymm hUsub (Finset.sdiff_eq_empty_iff_subset.mp hemp))
      have hbij : ∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
          ∑ R ∈ (Q \ U).powerset, (-1 : ℝ) ^ R.card := by
        refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
        · intro T hT
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [Finset.mem_powerset]
          exact Finset.sdiff_subset_sdiff hT.1 (Finset.Subset.refl U)
        · intro T₁ hT₁ T₂ hT₂ hEq
          rw [Finset.mem_filter] at hT₁ hT₂
          calc T₁ = (T₁ \ U) ∪ U := (Finset.sdiff_union_of_subset hT₁.2).symm
            _ = (T₂ \ U) ∪ U := by rw [hEq]
            _ = T₂ := Finset.sdiff_union_of_subset hT₂.2
        · intro R hR
          rw [Finset.mem_powerset] at hR
          refine ⟨R ∪ U, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hUsub, Finset.subset_union_right⟩
          · exact Finset.union_sdiff_cancel_right (Finset.disjoint_of_subset_left hR Finset.sdiff_disjoint)
        · intro T hT
          rw [Finset.mem_filter] at hT
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT.2]
      rw [hbij, hpow0 (Q \ U) hne', zero_mul]
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl Q)) h
  have hdiv_unam : ∀ (A T : Finset ℕ), A.Nonempty →
      dividend (unanimity A) T = if T = A then 1 else 0 := by
    intro A T hA
    unfold dividend unanimity; dsimp only
    by_cases hAT : A ⊆ T
    · have hfilt : ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * (if A.Nonempty ∧ A ⊆ U then 1 else 0) =
          ∑ U ∈ T.powerset.filter (fun U => A ⊆ U), (-1 : ℝ) ^ (T.card - U.card) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ => ?_
        by_cases hAU : A ⊆ U <;> simp [hA, hAU]
      rw [hfilt]
      by_cases hEq : T = A
      · subst hEq
        have hf1 : T.powerset.filter (fun U => T ⊆ U) = {T} := by
          ext U; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => by subst h; exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩
        rw [if_pos rfl, hf1, Finset.sum_singleton, Nat.sub_self, pow_zero]
      · rw [if_neg hEq]
        have hne : (T \ A).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          exact hEq (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hAT)
        have hbij : ∑ U ∈ T.powerset.filter (fun U => A ⊆ U), (-1 : ℝ) ^ (T.card - U.card) =
            ∑ R ∈ (T \ A).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun U _ => T \ U) ?_ ?_ ?_ ?_
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff (Finset.Subset.refl T) hU.2
          · intro U₁ hU₁ U₂ hU₂ hEq'
            rw [Finset.mem_filter, Finset.mem_powerset] at hU₁ hU₂
            calc U₁ = T \ (T \ U₁) := (Finset.sdiff_sdiff_eq_self hU₁.1).symm
              _ = T \ (T \ U₂) := by rw [hEq']
              _ = U₂ := Finset.sdiff_sdiff_eq_self hU₂.1
          · intro R hR
            rw [Finset.mem_powerset] at hR
            refine ⟨T \ R, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              refine ⟨Finset.sdiff_subset, fun a ha => Finset.mem_sdiff.mpr ⟨hAT ha, fun haR => (Finset.mem_sdiff.mp (hR haR)).2 ha⟩⟩
            · exact Finset.sdiff_sdiff_eq_self (hR.trans Finset.sdiff_subset)
          · intro U hU
            rw [Finset.mem_filter, Finset.mem_powerset] at hU
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.1]
        rw [hbij, hpow0 (T \ A) hne]
    · have hne : T ≠ A := fun h => hAT (h ▸ Finset.Subset.refl A)
      rw [if_neg hne]
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUT : U ⊆ T := Finset.mem_powerset.mp hU
      have hnot : ¬ A ⊆ U := fun h => hAT (h.trans hUT)
      simp [hnot]
  have hdiv_dummy : ∀ (N : Finset ℕ) (v : Game) (i : ℕ) (T : Finset ℕ),
      IsDummyPlayer N v i → T ⊆ N → i ∈ T → T ≠ {i} → dividend v T = 0 := by
    intro N v i T ⟨hiN, hdom⟩ hTN hiT hTne
    have hTe_ne : (T.erase i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply hTne
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hx
        by_contra hxi
        have : x ∈ T.erase i := Finset.mem_erase.mpr ⟨hxi, hx⟩
        rw [hemp] at this
        exact Finset.notMem_empty x this
      · intro hx; exact hx ▸ hiT
    unfold dividend
    have hTeq : T = insert i (T.erase i) := (Finset.insert_erase hiT).symm
    have hnot : i ∉ T.erase i := Finset.notMem_erase i T
    conv_lhs => rw [hTeq, Finset.powerset_insert]
    rw [Finset.sum_union]
    · rw [Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        have hstep : ∀ U ∈ (T.erase i).powerset,
            (-1 : ℝ) ^ (T.card - U.card) * v U +
            (-1 : ℝ) ^ (T.card - (insert i U).card) * v (insert i U) =
            (-1 : ℝ) ^ ((T.erase i).card - U.card) * v {i} := by
          intro U hU
          have hUsub : U ⊆ T.erase i := Finset.mem_powerset.mp hU
          have hiU : i ∉ U := fun h => hnot (hUsub h)
          have hUsubN : U ⊆ N.erase i := hUsub.trans (Finset.erase_subset_erase i hTN)
          have hcardT : T.card = (T.erase i).card + 1 := (Finset.card_erase_add_one hiT).symm
          have hcardU : (insert i U).card = U.card + 1 := Finset.card_insert_of_notMem hiU
          have hle : U.card ≤ (T.erase i).card := Finset.card_le_card hUsub
          rw [hdom U hUsubN, hcardT, hcardU]
          have hsub1 : (T.erase i).card + 1 - U.card = ((T.erase i).card - U.card) + 1 := by omega
          have hsub2 : (T.erase i).card + 1 - (U.card + 1) = (T.erase i).card - U.card := by omega
          rw [hsub1, hsub2, pow_succ]
          ring
        simp_rw [← hTeq]; rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
        have hbij : ∑ U ∈ (T.erase i).powerset, (-1 : ℝ) ^ ((T.erase i).card - U.card) =
            ∑ R ∈ (T.erase i).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun U _ => (T.erase i) \ U) ?_ ?_ ?_ ?_
          · intro U _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
          · intro U₁ hU₁ U₂ hU₂ hEq
            calc U₁ = (T.erase i) \ ((T.erase i) \ U₁) := (Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₁)).symm
              _ = (T.erase i) \ ((T.erase i) \ U₂) := by rw [hEq]
              _ = U₂ := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU₂)
          · intro R hR
            exact ⟨(T.erase i) \ R, Finset.mem_powerset.mpr Finset.sdiff_subset,
                   Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)⟩
          · intro U hU
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hU)]
        rw [hbij, hpow0 (T.erase i) hTe_ne, zero_mul]
      · intro R₁ hR₁ R₂ hR₂ hEq
        have h1 : i ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
        have h2 : i ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
        have := congrArg (fun X => X.erase i) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro R hR1 hR2
      rw [Finset.mem_image] at hR2
      obtain ⟨R', _, rfl⟩ := hR2
      exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self i R'))
  have hdiv_null : ∀ (N : Finset ℕ) (v : Game) (i : ℕ) (T : Finset ℕ),
      IsNullPlayer N v i → T ⊆ N → i ∈ T → dividend v T = 0 := by
    intro N v i T ⟨hiN, hnull⟩ hTN hiT
    have hvi : v {i} = 0 := by
      have h0 := hnull ∅ (Finset.empty_subset _)
      simpa [v.empty_worth] using h0
    by_cases hT : T = {i}
    · subst hT
      unfold dividend
      have hp : ({i} : Finset ℕ).powerset = {∅, {i}} := by ext X; simp [Finset.subset_singleton_iff]
      rw [hp, Finset.sum_pair (by simp)]
      simp [v.empty_worth, hvi]
    · exact hdiv_dummy N v i T ⟨hiN, fun U hU => by rw [hnull U hU, hvi, add_zero]⟩ hTN hiT hT
  have hdiv_perm : ∀ (π : Equiv.Perm ℕ) (v : Game) (T : Finset ℕ),
      dividend (permGame π v) (T.map π.toEmbedding) = dividend v T := by
    intro π v T
    unfold dividend permGame; dsimp only
    refine Finset.sum_bij (fun U _ => U.map π.symm.toEmbedding) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powerset] at hU ⊢
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨y, hyU, rfl⟩ := hx
      have hyT := hU hyU
      rw [Finset.mem_map] at hyT
      obtain ⟨z, hzT, rfl⟩ := hyT
      simpa using hzT
    · intro U₁ _ U₂ _ hEq
      have := congrArg (fun X => X.map π.toEmbedding) hEq
      simpa [Finset.map_map] using this
    · intro W hW
      rw [Finset.mem_powerset] at hW
      refine ⟨W.map π.toEmbedding, Finset.mem_powerset.mpr (Finset.map_subset_map.mpr hW), ?_⟩
      ext x; simp [Finset.mem_map]
    · intro U _
      simp [Finset.card_map]
  have hsv_eq : ∀ (N : Finset ℕ) (v : Game) (i : ℕ),
      shapleyValue N v i =
      ∑ T ∈ N.powerset.filter (fun T => i ∈ T), dividend v T / (T.card : ℝ) := by
    intro N v i
    unfold shapleyValue PlayerValue.ofFormula; dsimp only
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [hdiv_res N T v (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
  have hmp_not_mem : ∀ (N : Finset ℕ), mergedPlayer N ∉ N := by
    intro N h
    have hle : mergedPlayer N ≤ N.sup id := Finset.le_sup (f := id) h
    unfold mergedPlayer at hle
    omega
  have hmerge_lin : GroupLinearity mergeShapley := by
    intro N v w c S _ _
    have hmg_add : mergedGame N S (restrictGame N (addGame v w)) =
        addGame (mergedGame N S (restrictGame N v)) (mergedGame N S (restrictGame N w)) := by
      rfl
    have hmg_smul : mergedGame N S (restrictGame N (smulGame c v)) =
        smulGame c (mergedGame N S (restrictGame N v)) := by
      rfl
    unfold mergeShapley GroupValue.ofFormula; dsimp only
    rw [hmg_add, hmg_smul, hsv_eq, hsv_eq, hsv_eq, hsv_eq]
    constructor
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T _ => ?_
      have : dividend (addGame (mergedGame N S (restrictGame N v)) (mergedGame N S (restrictGame N w))) T =
          dividend (mergedGame N S (restrictGame N v)) T + dividend (mergedGame N S (restrictGame N w)) T := by
        unfold dividend addGame; dsimp only; simp_rw [mul_add, Finset.sum_add_distrib]
      rw [this, add_div]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => ?_
      have : dividend (smulGame c (mergedGame N S (restrictGame N v))) T =
          c * dividend (mergedGame N S (restrictGame N v)) T := by
        unfold dividend smulGame; dsimp only; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U _ => by ring
      rw [this, mul_div_assoc]
  have hlin_rep_gen : ∀ (φ : GroupValue), GroupLinearity φ →
      ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
      φ N v S = ∑ T ∈ N.powerset.filter Finset.Nonempty, φ N (unanimity T) S * dividend v T := by
    intro φ hlin N v S hSN hSne
    let linGame : Finset (Finset ℕ) → Game := fun F =>
      ⟨fun Q => ∑ T ∈ F, dividend v T * unanimity T Q, by simp [unanimity, Finset.nonempty_iff_ne_empty]⟩
    have hzero : φ N zeroGame S = 0 := by
      have hz := (hlin N zeroGame zeroGame 0 S hSN hSne).2
      have hsm : smulGame 0 zeroGame = zeroGame := by simp [smulGame, zeroGame]
      rw [hsm, zero_mul] at hz; exact hz
    have hphi_lin : ∀ F : Finset (Finset ℕ),
        φ N (linGame F) S = ∑ T ∈ F, φ N (unanimity T) S * dividend v T := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        have : linGame ∅ = zeroGame := by simp [linGame, zeroGame]
        rw [this, hzero, Finset.sum_empty]
      | insert a F ha ih =>
        have hEq : linGame (insert a F) = addGame (smulGame (dividend v a) (unanimity a)) (linGame F) := by
          simp only [linGame, addGame, smulGame, Game.mk.injEq]
          funext Q; rw [Finset.sum_insert ha]
        rw [hEq, (hlin N _ _ 1 S hSN hSne).1, (hlin N _ (unanimity a) (dividend v a) S hSN hSne).2,
            ih, Finset.sum_insert ha]
        ring
    have hres_eq : restrictGame N v = restrictGame N (linGame (N.powerset.filter Finset.Nonempty)) := by
      simp only [restrictGame, linGame, Game.mk.injEq]
      funext Q
      have hQN : Q ∩ N ⊆ N := Finset.inter_subset_right
      calc v (Q ∩ N) = ∑ T ∈ (Q ∩ N).powerset, dividend v T := (hmob v (Q ∩ N)).symm
        _ = ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * unanimity T (Q ∩ N) := by
          unfold unanimity; dsimp only
          have hsub : (Q ∩ N).powerset.filter Finset.Nonempty ⊆ N.powerset.filter Finset.Nonempty := by
            intro T hT; rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
            exact ⟨hT.1.trans hQN, hT.2⟩
          rw [← Finset.sum_subset (Finset.filter_subset Finset.Nonempty (Q ∩ N).powerset)]
          · calc ∑ T ∈ (Q ∩ N).powerset.filter Finset.Nonempty, dividend v T
                = ∑ T ∈ (Q ∩ N).powerset.filter Finset.Nonempty, dividend v T * (if T.Nonempty ∧ T ⊆ Q ∩ N then 1 else 0) := by
                  refine Finset.sum_congr rfl fun T hT => ?_
                  rw [Finset.mem_filter, Finset.mem_powerset] at hT
                  simp [hT.1, hT.2]
              _ = ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * (if T.Nonempty ∧ T ⊆ Q ∩ N then 1 else 0) := by
                  refine Finset.sum_subset hsub fun T hT hnot => ?_
                  rw [Finset.mem_filter, Finset.mem_powerset] at hT
                  have hnotQ : ¬ T ⊆ Q ∩ N := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h, hT.2⟩)
                  simp [hnotQ]
          · intro T hT hnot
            have : T = ∅ := by
              by_contra hne
              exact hnot (Finset.mem_filter.mpr ⟨hT, Finset.nonempty_iff_ne_empty.mpr hne⟩)
            subst this; simp [dividend, v.empty_worth]
    rw [φ.is_local N v S, hres_eq, ← φ.is_local N _ S, hphi_lin]
  have hmerge_unam : ∀ (N T S : Finset ℕ), T ⊆ N → T.Nonempty → S ⊆ N → S.Nonempty →
      mergeShapley N (unanimity T) S =
      if (S ∩ T).Nonempty then 1 / (((T \ S).card + 1 : ℕ) : ℝ) else 0 := by
    intro N T S hTN hTne hSN hSne
    unfold mergeShapley GroupValue.ofFormula; dsimp only
    have hmpN : mergedPlayer N ∉ N := hmp_not_mem N
    by_cases hST : (S ∩ T).Nonempty
    · rw [if_pos hST]
      let T' : Finset ℕ := insert (mergedPlayer N) (T \ S)
      have hT'sub : T' ⊆ mergeCarrier N S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_sdiff] at hx'
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hTN hx'.1, hx'.2⟩)
      have hT'ne : T'.Nonempty := Finset.insert_nonempty _ _
      have hres_eq : restrictGame (mergeCarrier N S) (mergedGame N S (restrictGame N (unanimity T))) =
          restrictGame (mergeCarrier N S) (unanimity T') := by
        simp only [restrictGame, mergedGame, unanimity, Game.mk.injEq]
        funext U
        have hiff : T ⊆ unmergeCoalition N S (U ∩ mergeCarrier N S) ∩ N ↔ T' ⊆ U ∩ mergeCarrier N S := by
          constructor
          · intro h x hx
            have hSub : T ⊆ unmergeCoalition N S (U ∩ mergeCarrier N S) := h.trans Finset.inter_subset_left
            have hmpU : mergedPlayer N ∈ U ∩ mergeCarrier N S := by
              by_contra hnot
              obtain ⟨s, hs⟩ := hST
              rw [Finset.mem_inter] at hs
              have hsU := hSub hs.2
              unfold unmergeCoalition at hsU
              rw [if_neg hnot] at hsU
              have hsMC := (Finset.mem_inter.mp hsU).2
              rcases Finset.mem_insert.mp hsMC with hEq | hsNS
              · exact hmpN (hEq ▸ hSN hs.1)
              · exact (Finset.mem_sdiff.mp hsNS).2 hs.1
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hmpU
            · rw [Finset.mem_sdiff] at hx'
              have hxU := hSub hx'.1
              unfold unmergeCoalition at hxU
              rw [if_pos hmpU, Finset.mem_union] at hxU
              rcases hxU with hxE | hxS
              · exact Finset.mem_of_mem_erase hxE
              · exact absurd hxS hx'.2
          · intro h x hxT
            refine Finset.mem_inter.mpr ⟨?_, hTN hxT⟩
            have hmpU : mergedPlayer N ∈ U ∩ mergeCarrier N S := h (Finset.mem_insert_self _ _)
            unfold unmergeCoalition
            rw [if_pos hmpU, Finset.mem_union]
            by_cases hxS : x ∈ S
            · exact Or.inr hxS
            · left
              have hxU : x ∈ U ∩ mergeCarrier N S := h (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxT, hxS⟩))
              exact Finset.mem_erase.mpr ⟨fun hEq => hmpN (hEq ▸ hTN hxT), hxU⟩
        simp [hTne, hT'ne, hiff]
      rw [shapleyValue.is_local, hres_eq, ← shapleyValue.is_local, hsv_eq]
      rw [Finset.sum_eq_single T']
      · rw [hdiv_unam T' T' hT'ne, if_pos rfl]
        have hnot : mergedPlayer N ∉ T \ S := fun h => hmpN (hTN (Finset.mem_sdiff.mp h).1)
        simp [T', Finset.card_insert_of_notMem hnot]
      · intro A _ hAne; rw [hdiv_unam T' A hT'ne, if_neg hAne, zero_div]
      · intro h; exfalso; apply h
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hT'sub, Finset.mem_insert_self _ _⟩
    · rw [if_neg hST]
      have hres_eq : restrictGame (mergeCarrier N S) (mergedGame N S (restrictGame N (unanimity T))) =
          restrictGame (mergeCarrier N S) (unanimity T) := by
        simp only [restrictGame, mergedGame, unanimity, Game.mk.injEq]
        funext U
        have hiff : T ⊆ unmergeCoalition N S (U ∩ mergeCarrier N S) ∩ N ↔ T ⊆ U ∩ mergeCarrier N S := by
          constructor
          · intro h x hxT
            have hxU := (Finset.mem_inter.mp (h hxT)).1
            have hxnotS : x ∉ S := fun hxS => hST ⟨x, Finset.mem_inter.mpr ⟨hxS, hxT⟩⟩
            unfold unmergeCoalition at hxU
            split_ifs at hxU with hmpU
            · rcases Finset.mem_union.mp hxU with hxE | hxS
              · exact Finset.mem_of_mem_erase hxE
              · exact absurd hxS hxnotS
            · exact hxU
          · intro h x hxT
            refine Finset.mem_inter.mpr ⟨?_, hTN hxT⟩
            have hxU := h hxT
            unfold unmergeCoalition
            split_ifs with hmpU
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨fun hEq => hmpN (hEq ▸ hTN hxT), hxU⟩))
            · exact hxU
        simp [hTne, hiff]
      rw [shapleyValue.is_local, hres_eq, ← shapleyValue.is_local, hsv_eq]
      refine Finset.sum_eq_zero fun A hA => ?_
      rw [Finset.mem_filter] at hA
      have hAne : A ≠ T := fun hEq => hmpN (hTN (hEq ▸ hA.2))
      rw [hdiv_unam T A hTne, if_neg hAne, zero_div]
  have hmerge_eq : ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
      mergeShapley N v S =
      ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), dividend v T / (((T \ S).card + 1 : ℕ) : ℝ) := by
    intro N v S hSN hSne
    rw [hlin_rep_gen mergeShapley hmerge_lin N v S hSN hSne]
    have h1 : ∀ T ∈ N.powerset.filter Finset.Nonempty,
        mergeShapley N (unanimity T) S * dividend v T =
        if (S ∩ T).Nonempty then dividend v T / (((T \ S).card + 1 : ℕ) : ℝ) else 0 := by
      intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [hmerge_unam N T S hT.1 hT.2 hSN hSne]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hTN, _⟩, hST⟩; exact ⟨hTN, hST⟩
    · rintro ⟨hTN, ⟨x, hx⟩⟩; exact ⟨⟨hTN, ⟨x, (Finset.mem_inter.mp hx).2⟩⟩, ⟨x, hx⟩⟩
  have hmerge_axioms :
      ExtendsPlayerValue mergeShapley shapleyValue ∧ GroupLinearity mergeShapley ∧
      GroupSymmetry mergeShapley ∧ GroupDummyPlayer mergeShapley ∧
      GroupNullOut mergeShapley ∧ DummyCoalitionAxiom mergeShapley := by
    refine ⟨?_, hmerge_lin, ?_, ?_, ?_, ?_⟩
    · intro N v i hi
      rw [hmerge_eq N v {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i), hsv_eq]
      refine Finset.sum_congr ?_ fun T hT => ?_
      · ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hTN, ⟨x, hx⟩⟩
          rw [Finset.mem_inter, Finset.mem_singleton] at hx
          exact ⟨hTN, hx.1 ▸ hx.2⟩
        · rintro ⟨hTN, hiT⟩
          exact ⟨hTN, ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hiT⟩⟩⟩
      · have hiT : i ∈ T := (Finset.mem_filter.mp hT).2
        have hcard : (T \ {i}).card + 1 = T.card := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.card_erase_add_one hiT
        rw [hcard]
    · intro N v π hN S hSN hSne
      have hSmap_sub : S.map π.toEmbedding ⊆ N := by
        rw [← hN]; exact Finset.map_subset_map.mpr hSN
      rw [hmerge_eq N v S hSN hSne, hmerge_eq N (permGame π v) (S.map π.toEmbedding) hSmap_sub hSne.map]
      refine Finset.sum_bij (fun T _ => T.map π.toEmbedding) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        refine ⟨by rw [← hN]; exact Finset.map_subset_map.mpr hT.1, ?_⟩
        obtain ⟨x, hx⟩ := hT.2
        rw [Finset.mem_inter] at hx
        exact ⟨π x, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨x, hx.1, rfl⟩, Finset.mem_map.mpr ⟨x, hx.2, rfl⟩⟩⟩
      · intro T₁ _ T₂ _ hEq
        have := congrArg (fun X => X.map π.symm.toEmbedding) hEq
        simpa [Finset.map_map] using this
      · intro U hU
        rw [Finset.mem_filter, Finset.mem_powerset] at hU
        refine ⟨U.map π.symm.toEmbedding, ?_, by ext x; simp⟩
        rw [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · intro x hx
          rw [Finset.mem_map] at hx
          obtain ⟨y, hyU, rfl⟩ := hx
          have hyN : y ∈ N.map π.toEmbedding := hN.symm ▸ hU.1 hyU
          rw [Finset.mem_map] at hyN
          obtain ⟨z, hzN, rfl⟩ := hyN
          simpa using hzN
        · obtain ⟨y, hy⟩ := hU.2
          rw [Finset.mem_inter, Finset.mem_map] at hy
          obtain ⟨⟨x, hxS, rfl⟩, hyU⟩ := hy
          exact ⟨x, Finset.mem_inter.mpr ⟨hxS, Finset.mem_map.mpr ⟨π x, hyU, by simp⟩⟩⟩
      · intro T _
        rw [hdiv_perm]
        have hsd : (T.map π.toEmbedding) \ (S.map π.toEmbedding) = (T \ S).map π.toEmbedding := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨⟨x, hxT, rfl⟩, hnot⟩
            exact ⟨x, ⟨hxT, fun hxS => hnot ⟨x, hxS, rfl⟩⟩, rfl⟩
          · rintro ⟨x, ⟨hxT, hxnotS⟩, rfl⟩
            exact ⟨⟨x, hxT, rfl⟩, fun ⟨z, hzS, hEq⟩ => hxnotS (π.injective hEq ▸ hzS)⟩
        rw [hsd, Finset.card_map]
    · intro N v i hdom
      have hsing_i : mergeShapley N v {i} = v {i} := by
        rw [hmerge_eq N v {i} (Finset.singleton_subset_iff.mpr hdom.1) (Finset.singleton_nonempty i)]
        rw [Finset.sum_eq_single {i}]
        · have hdiv1 : dividend v {i} = v {i} := by
            unfold dividend
            have hp : ({i} : Finset ℕ).powerset = {∅, {i}} := by ext X; simp [Finset.subset_singleton_iff]
            rw [hp, Finset.sum_pair (by simp)]; simp [v.empty_worth]
          simp [hdiv1]
        · intro T hT hTne
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          obtain ⟨x, hx⟩ := hT.2
          rw [Finset.mem_inter, Finset.mem_singleton] at hx
          rw [hdiv_dummy N v i T hdom hT.1 (hx.1 ▸ hx.2) hTne, zero_div]
        · intro h; exfalso; apply h
          rw [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.singleton_subset_iff.mpr hdom.1, ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, Finset.mem_singleton_self i⟩⟩⟩
      constructor
      · exact hsing_i
      · intro S hS hSne
        have hSN : S ⊆ N := hS.trans (Finset.erase_subset i N)
        have hiS : i ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
        have hiSN : insert i S ⊆ N := Finset.insert_subset hdom.1 hSN
        rw [hmerge_eq N v (insert i S) hiSN (Finset.insert_nonempty i S), hmerge_eq N v S hSN hSne]
        have hsub : N.powerset.filter (fun T => (S ∩ T).Nonempty) ⊆
            N.powerset.filter (fun T => (insert i S ∩ T).Nonempty) := by
          intro T hT
          rw [Finset.mem_filter] at hT ⊢
          refine ⟨hT.1, ?_⟩
          obtain ⟨x, hx⟩ := hT.2
          rw [Finset.mem_inter] at hx
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx.1, hx.2⟩⟩
        have hmem_i : {i} ∈ (N.powerset.filter (fun T => (insert i S ∩ T).Nonempty)) \ (N.powerset.filter (fun T => (S ∩ T).Nonempty)) := by
          rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨⟨Finset.singleton_subset_iff.mpr hdom.1, ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_insert_self i S, Finset.mem_singleton_self i⟩⟩⟩, ?_⟩
          rintro ⟨_, ⟨x, hx⟩⟩
          rw [Finset.mem_inter, Finset.mem_singleton] at hx
          exact hiS (hx.2 ▸ hx.1)
        rw [← Finset.sum_sdiff hsub]
        have hsdiff_val : ∑ T ∈ (N.powerset.filter (fun T => (insert i S ∩ T).Nonempty)) \ (N.powerset.filter (fun T => (S ∩ T).Nonempty)), dividend v T / (((T \ insert i S).card + 1 : ℕ) : ℝ) = v {i} := by
          rw [Finset.sum_eq_single {i}]
          · have hdiv1 : dividend v {i} = v {i} := by
              unfold dividend
              have hp : ({i} : Finset ℕ).powerset = {∅, {i}} := by ext X; simp [Finset.subset_singleton_iff]
              rw [hp, Finset.sum_pair (by simp)]; simp [v.empty_worth]
            have hsd : ({i} : Finset ℕ) \ insert i S = ∅ := by
              rw [Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]; exact Finset.mem_insert_self i S
            rw [hdiv1, hsd]; simp
          · intro T hT hTne
            rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_powerset] at hT
            have hiT : i ∈ T := by
              obtain ⟨x, hx⟩ := hT.1.2
              rw [Finset.mem_inter, Finset.mem_insert] at hx
              rcases hx.1 with rfl | hxS
              · exact hx.2
              · exact absurd ⟨hT.1.1, ⟨x, Finset.mem_inter.mpr ⟨hxS, hx.2⟩⟩⟩ hT.2
            rw [hdiv_dummy N v i T hdom hT.1.1 hiT hTne, zero_div]
          · intro h; exact absurd hmem_i h
        have hcongr : ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), dividend v T / (((T \ insert i S).card + 1 : ℕ) : ℝ) =
            ∑ T ∈ N.powerset.filter (fun T => (S ∩ T).Nonempty), dividend v T / (((T \ S).card + 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          by_cases hiT : i ∈ T
          · have hTne : T ≠ {i} := by
              intro hEq
              obtain ⟨x, hx⟩ := hT.2
              rw [hEq, Finset.mem_inter, Finset.mem_singleton] at hx
              exact hiS (hx.2 ▸ hx.1)
            rw [hdiv_dummy N v i T hdom hT.1 hiT hTne, zero_div, zero_div]
          · have hsd : T \ insert i S = T \ S := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
              constructor
              · rintro ⟨hxT, hnot⟩; exact ⟨hxT, fun hxS => hnot (Or.inr hxS)⟩
              · rintro ⟨hxT, hxnotS⟩; exact ⟨hxT, fun h => h.elim (fun hEq => hiT (hEq ▸ hxT)) hxnotS⟩
            rw [hsd]
        rw [hsdiff_val, hcongr, add_comm]
    · intro N v i S hnull hS hSne
      have hSN : S ⊆ N := hS.trans (Finset.erase_subset i N)
      rw [hmerge_eq N v S hSN hSne, hmerge_eq (N.erase i) (restrictGame (N.erase i) v) S hS hSne]
      have hsub : (N.erase i).powerset.filter (fun T => (S ∩ T).Nonempty) ⊆
          N.powerset.filter (fun T => (S ∩ T).Nonempty) := by
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact ⟨hT.1.trans (Finset.erase_subset i N), hT.2⟩
      have hsum_res : ∑ T ∈ (N.erase i).powerset.filter (fun T => (S ∩ T).Nonempty),
          dividend (restrictGame (N.erase i) v) T / (((T \ S).card + 1 : ℕ) : ℝ) =
          ∑ T ∈ (N.erase i).powerset.filter (fun T => (S ∩ T).Nonempty),
          dividend v T / (((T \ S).card + 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun T hT => by rw [hdiv_res (N.erase i) T v (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
      rw [hsum_res]
      symm
      refine Finset.sum_subset hsub fun T hT hnot => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hiT : i ∈ T := by
        by_contra hi
        apply hnot
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.subset_erase.mpr ⟨hT.1, hi⟩, hT.2⟩
      rw [hdiv_null N v i T hnull hT.1 hiT, zero_div]
    · intro N v S hSne ⟨hSN, hdumS⟩
      unfold mergeShapley GroupValue.ofFormula; dsimp only
      have hmpN : mergedPlayer N ∉ N := hmp_not_mem N
      have hmp_dom : IsDummyPlayer (mergeCarrier N S) (mergedGame N S (restrictGame N v)) (mergedPlayer N) := by
        refine ⟨Finset.mem_insert_self _ _, fun U hU => ?_⟩
        have hUsub : U ⊆ N \ S := by
          intro x hx
          have hx' := Finset.mem_erase.mp (hU hx)
          rcases Finset.mem_insert.mp hx'.2 with hEq | hxNS
          · exact absurd hEq hx'.1
          · exact hxNS
        have hmpU : mergedPlayer N ∉ U := fun h => (Finset.mem_erase.mp (hU h)).1 rfl
        have hUN : U ⊆ N := hUsub.trans Finset.sdiff_subset
        have hUSN : U ∪ S ⊆ N := Finset.union_subset hUN hSN
        unfold mergedGame restrictGame unmergeCoalition; dsimp only
        rw [if_pos (Finset.mem_insert_self _ _), if_neg hmpU, if_pos (Finset.mem_singleton_self _)]
        rw [Finset.erase_insert hmpU, Finset.erase_singleton, Finset.empty_union]
        rw [Finset.inter_eq_left.mpr hUSN, Finset.inter_eq_left.mpr hUN, Finset.inter_eq_left.mpr hSN]
        exact hdumS U hUsub
      rw [hsv_eq]
      rw [Finset.sum_eq_single {mergedPlayer N}]
      · have hdiv1 : dividend (mergedGame N S (restrictGame N v)) {mergedPlayer N} = v S := by
          unfold dividend
          have hp : ({mergedPlayer N} : Finset ℕ).powerset = {∅, {mergedPlayer N}} := by ext X; simp [Finset.subset_singleton_iff]
          rw [hp, Finset.sum_pair (by simp)]
          have hv1 : mergedGame N S (restrictGame N v) {mergedPlayer N} = v S := by
            unfold mergedGame restrictGame unmergeCoalition; dsimp only
            rw [if_pos (Finset.mem_singleton_self _), Finset.erase_singleton, Finset.empty_union, Finset.inter_eq_left.mpr hSN]
          simp [(mergedGame N S (restrictGame N v)).empty_worth, hv1]
        simp [hdiv1]
      · intro T hT hTne
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        rw [hdiv_dummy _ _ _ T hmp_dom hT.1 hT.2 hTne, zero_div]
      · intro h; exfalso; apply h
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _), Finset.mem_singleton_self _⟩
  refine ⟨hmerge_axioms, ?_⟩
  intro φ ⟨hext, hlin, _, hdum, hnout, hdumC⟩
  have hunam_null : ∀ (M T : Finset ℕ) (j : ℕ), T ⊆ M → j ∈ M → j ∉ T →
      IsNullPlayer M (unanimity T) j := by
    intro M T j _ hjM hjT
    refine ⟨hjM, fun U _ => ?_⟩
    unfold unanimity; dsimp only
    have hiff : T ⊆ insert j U ↔ T ⊆ U := by
      constructor
      · intro h x hx
        rcases Finset.mem_insert.mp (h hx) with rfl | hxU
        · exact absurd hx hjT
        · exact hxU
      · intro h x hx; exact Finset.mem_insert_of_mem (h hx)
    simp [hiff]
  have hunam_nout : ∀ (k : ℕ) (M T R : Finset ℕ),
      (M \ T).card = k → T ⊆ M → R ⊆ T → R.Nonempty →
      φ M (unanimity T) R = φ T (unanimity T) R := by
    intro k
    induction k with
    | zero =>
      intro M T R hk hTM _ _
      have hEq : M = T := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)) hTM
      subst hEq; rfl
    | succ k ih =>
      intro M T R hk hTM hRT hRne
      have hne : (M \ T).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      rw [Finset.mem_sdiff] at hj
      have hnull := hunam_null M T j hTM hj.1 hj.2
      have hRsub : R ⊆ M.erase j := Finset.subset_erase.mpr ⟨hRT.trans hTM, fun hjR => hj.2 (hRT hjR)⟩
      have hstep := hnout M (unanimity T) j R hnull hRsub hRne
      rw [hstep, ← φ.is_local (M.erase j) (unanimity T) R]
      have hTsub : T ⊆ M.erase j := Finset.subset_erase.mpr ⟨hTM, hj.2⟩
      have hcard : ((M.erase j) \ T).card = k := by
        have hEq : (M.erase j) \ T = (M \ T).erase j := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
        rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hj), hk]
        omega
      exact ih (M.erase j) T R hcard hTsub hRT hRne
  have hdiag : ∀ (k : ℕ) (T R : Finset ℕ),
      R.card = k + 1 → R ⊆ T →
      φ T (unanimity T) R = 1 / (((T \ R).card + 1 : ℕ) : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro T R hRcard hRT
      obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hRcard
      have hrT : r ∈ T := hRT (Finset.mem_singleton_self r)
      rw [hext T (unanimity T) r hrT, hsv_eq]
      rw [Finset.sum_eq_single T]
      · rw [hdiv_unam T T ⟨r, hrT⟩, if_pos rfl]
        have hcard : (T \ {r}).card + 1 = T.card := by
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.card_erase_add_one hrT
        rw [hcard]
      · intro A _ hAne; rw [hdiv_unam T A ⟨r, hrT⟩, if_neg hAne, zero_div]
      · intro h; exfalso; apply h
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.Subset.refl T, hrT⟩
    | succ k ih =>
      intro T R hRcard hRT
      have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r, hrR⟩ := hRne
      have hrT : r ∈ T := hRT hrR
      have hRe_card : (R.erase r).card = k + 1 := by
        rw [Finset.card_erase_of_mem hrR, hRcard]; omega
      have hRe_ne : (R.erase r).Nonempty := Finset.card_pos.mp (by omega)
      let M : Finset ℕ := T.erase r
      have hMne : M.Nonempty := hRe_ne.mono (Finset.erase_subset_erase r hRT)
      let w : Game := ⟨fun Q => if Q = M then 1 else 0, by
        simp [(Finset.nonempty_iff_ne_empty.mp hMne).symm]⟩
      have hw_dumC : IsDummyCoalition T w R := by
        refine ⟨hRT, fun U hU => ?_⟩
        have h1 : U ∪ R ≠ M := by
          intro hEq
          have : r ∈ M := hEq ▸ Finset.mem_union_right U hrR
          exact Finset.notMem_erase r T this
        have h2 : U ≠ M := by
          intro hEq
          obtain ⟨s, hs⟩ := hRe_ne
          have hsM : s ∈ M := Finset.erase_subset_erase r hRT hs
          have hsU : s ∈ U := hEq.symm ▸ hsM
          exact (Finset.mem_sdiff.mp (hU hsU)).2 (Finset.mem_of_mem_erase hs)
        have h3 : R ≠ M := by
          intro hEq
          have : r ∈ M := hEq ▸ hrR
          exact Finset.notMem_erase r T this
        simp [w, h1, h2, h3]
      have hwR : w R = 0 := by
        have : R ≠ M := fun hEq => by have : r ∈ M := hEq ▸ hrR; exact Finset.notMem_erase r T this
        simp [w, this]
      have hphi_w : φ T w R = 0 := by
        rw [hdumC T w R ⟨r, hrR⟩ hw_dumC, hwR]
      have hdiv_w : ∀ A ∈ T.powerset.filter Finset.Nonempty,
          dividend w A = if A = M then 1 else if A = T then -1 else 0 := by
        intro A hA
        have hAT : A ⊆ T := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
        unfold dividend w; dsimp only
        by_cases hAM : A = M
        · subst hAM
          rw [if_pos rfl, Finset.sum_eq_single M]
          · simp
          · intro U _ hUM; simp [hUM]
          · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl M)) h
        · rw [if_neg hAM]
          by_cases hATeq : A = T
          · rw [hATeq, if_pos rfl, Finset.sum_eq_single M]
            · have hcard : T.card - M.card = 1 := by
                have := Finset.card_erase_add_one hrT
                dsimp [M]; omega
              rw [hcard]; simp
            · intro U _ hUM; simp [hUM]
            · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.erase_subset r T)) h
          · rw [if_neg hATeq]
            refine Finset.sum_eq_zero fun U hU => ?_
            have hUA : U ⊆ A := Finset.mem_powerset.mp hU
            have hUM : U ≠ M := by
              intro hEq; subst hEq
              have hMT : M ⊆ A := hUA
              by_cases hrA : r ∈ A
              · apply hATeq
                ext x; constructor
                · exact fun hx => hAT hx
                · intro hx
                  by_cases hxr : x = r
                  · exact hxr ▸ hrA
                  · exact hMT (Finset.mem_erase.mpr ⟨hxr, hx⟩)
              · apply hAM
                ext x; constructor
                · intro hx; exact Finset.mem_erase.mpr ⟨fun hEq => hrA (hEq ▸ hx), hAT hx⟩
                · exact fun hx => hMT hx
            simp [hUM]
      have hrep := hlin_rep_gen φ hlin T w R hRT ⟨r, hrR⟩
      rw [hphi_w] at hrep
      have hsum_w : ∑ A ∈ T.powerset.filter Finset.Nonempty, φ T (unanimity A) R * dividend w A =
          φ T (unanimity M) R - φ T (unanimity T) R := by
        have hMmem : M ∈ T.powerset.filter Finset.Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset r T), hMne⟩
        have hTmem : T ∈ T.powerset.filter Finset.Nonempty :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl T), ⟨r, hrT⟩⟩
        have hMTne : M ≠ T := fun hEq => by have : r ∈ M := hEq.symm ▸ hrT; exact Finset.notMem_erase r T this
        have hpair_sub : ({M, T} : Finset (Finset ℕ)) ⊆ T.powerset.filter Finset.Nonempty := by
          intro A hA
          rcases Finset.mem_insert.mp hA with rfl | hA'
          · exact hMmem
          · rw [Finset.mem_singleton.mp hA']; exact hTmem
        rw [← Finset.sum_subset hpair_sub]
        · rw [Finset.sum_pair hMTne, hdiv_w M hMmem, hdiv_w T hTmem, if_pos rfl, if_neg hMTne.symm, if_pos rfl]
          ring
        · intro A hA hnot
          have hAM : A ≠ M := fun h => hnot (by simp [h])
          have hAT : A ≠ T := fun h => hnot (by simp [h])
          rw [hdiv_w A hA, if_neg hAM, if_neg hAT, mul_zero]
      rw [hsum_w] at hrep
      have hphi_eq : φ T (unanimity T) R = φ T (unanimity M) R := by linarith
      have hr_null := hunam_null T M r (Finset.erase_subset r T) hrT (Finset.notMem_erase r T)
      have hvr : unanimity M {r} = 0 := by
        unfold unanimity; dsimp only
        have : ¬ M ⊆ {r} := fun h => by
          obtain ⟨m, hm⟩ := hMne
          exact (Finset.mem_erase.mp hm).1 (Finset.mem_singleton.mp (h hm))
        simp [this]
      have hr_dom : IsDummyPlayer T (unanimity M) r :=
        ⟨hr_null.1, fun U hU => by rw [hr_null.2 U hU, hvr, add_zero]⟩
      have hpeel_r : φ T (unanimity M) R = φ T (unanimity M) (R.erase r) := by
        conv_lhs => rw [← Finset.insert_erase hrR]
        rw [(hdum T (unanimity M) r hr_dom).2 (R.erase r) (Finset.erase_subset_erase r hRT) hRe_ne, hvr, add_zero]
      have hnout_r := hunam_nout (T \ M).card T M (R.erase r) rfl (Finset.erase_subset r T)
        (Finset.erase_subset_erase r hRT) hRe_ne
      rw [hphi_eq, hpeel_r, hnout_r, ih M (R.erase r) hRe_card (Finset.erase_subset_erase r hRT)]
      have hsd_eq : M \ R.erase r = T \ R := by
        ext x; simp only [M, Finset.mem_sdiff, Finset.mem_erase]
        constructor
        · rintro ⟨⟨hxr, hxT⟩, hnot⟩; exact ⟨hxT, fun hxR => hnot ⟨hxr, hxR⟩⟩
        · rintro ⟨hxT, hxnotR⟩; exact ⟨⟨fun hEq => hxnotR (hEq ▸ hrR), hxT⟩, fun h => hxnotR h.2⟩
      rw [hsd_eq]
  have hunam_val : ∀ (N T S : Finset ℕ), T ⊆ N → T.Nonempty → S ⊆ N → S.Nonempty →
      φ N (unanimity T) S = if (S ∩ T).Nonempty then 1 / (((T \ S).card + 1 : ℕ) : ℝ) else 0 := by
    intro N T S hTN hTne hSN hSne
    have hdom_out : ∀ i ∈ N, i ∉ T → IsDummyPlayer N (unanimity T) i ∧ unanimity T {i} = 0 := by
      intro i hiN hiT
      have hnull := hunam_null N T i hTN hiN hiT
      have hvi : unanimity T {i} = 0 := by
        unfold unanimity; dsimp only
        have : ¬ T ⊆ {i} := fun h => by
          obtain ⟨t, ht⟩ := hTne
          have hti : t = i := Finset.mem_singleton.mp (h ht)
          exact hiT (hti ▸ ht)
        simp [this]
      exact ⟨⟨hnull.1, fun U hU => by rw [hnull.2 U hU, hvi, add_zero]⟩, hvi⟩
    by_cases hST : (S ∩ T).Nonempty
    · rw [if_pos hST]
      have hpeel : ∀ (k : ℕ) (R : Finset ℕ),
          (R \ T).card = k → R ⊆ N → (R ∩ T).Nonempty →
          φ N (unanimity T) R = φ N (unanimity T) (R ∩ T) := by
        intro k
        induction k with
        | zero =>
          intro R hk _ _
          have hRT : R ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hk)
          rw [Finset.inter_eq_left.mpr hRT]
        | succ k ih =>
          intro R hk hRN hRne
          have hne : (R \ T).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i, hi⟩ := hne
          rw [Finset.mem_sdiff] at hi
          have ⟨hdom, hvi⟩ := hdom_out i (hRN hi.1) hi.2
          have hRe_sub : R.erase i ⊆ N.erase i := Finset.erase_subset_erase i hRN
          have hRe_inter : (R.erase i) ∩ T = R ∩ T := by
            ext x; simp only [Finset.mem_inter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, hxR⟩, hxT⟩; exact ⟨hxR, hxT⟩
            · rintro ⟨hxR, hxT⟩; exact ⟨⟨fun h => hi.2 (h ▸ hxT), hxR⟩, hxT⟩
          have hRe_ne : (R.erase i).Nonempty := by
            obtain ⟨x, hx⟩ := hRne
            rw [← hRe_inter, Finset.mem_inter] at hx
            exact ⟨x, hx.1⟩
          have hcard : ((R.erase i) \ T).card = k := by
            have hEq : (R.erase i) \ T = (R \ T).erase i := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
            rw [hEq, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hi), hk]; omega
          conv_lhs => rw [← Finset.insert_erase hi.1]
          rw [(hdum N (unanimity T) i hdom).2 (R.erase i) hRe_sub hRe_ne, hvi, add_zero]
          rw [ih (R.erase i) hcard ((Finset.erase_subset i R).trans hRN) (hRe_inter.symm ▸ hRne), hRe_inter]
      rw [hpeel (S \ T).card S rfl hSN hST,
          hunam_nout (N \ T).card N T (S ∩ T) rfl hTN Finset.inter_subset_right hST]
      have hpos : 0 < (S ∩ T).card := Finset.card_pos.mpr hST
      rw [hdiag ((S ∩ T).card - 1) T (S ∩ T) (by omega) Finset.inter_subset_right]
      have hsd : T \ (S ∩ T) = T \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
      rw [hsd]
    · rw [if_neg hST]
      rw [Finset.not_nonempty_iff_eq_empty] at hST
      have hzero_S : ∀ (R : Finset ℕ), R ⊆ N → R.Nonempty → R ∩ T = ∅ → φ N (unanimity T) R = 0 := by
        intro R
        induction R using Finset.induction_on with
        | empty => intro _ hne _; exact absurd hne (by simp)
        | insert a R ha ih =>
          intro hRN _ hRT
          have haN : a ∈ N := hRN (Finset.mem_insert_self a R)
          have haT : a ∉ T := by
            intro h
            have : a ∈ insert a R ∩ T := Finset.mem_inter.mpr ⟨Finset.mem_insert_self a R, h⟩
            rw [hRT] at this; exact Finset.notMem_empty a this
          have ⟨hdom, hvi⟩ := hdom_out a haN haT
          by_cases hR : R = ∅
          · subst hR; change φ N (unanimity T) {a} = 0; rw [(hdum N (unanimity T) a hdom).1, hvi]
          · have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
            have hRsub : R ⊆ N.erase a := Finset.subset_erase.mpr ⟨(Finset.subset_insert a R).trans hRN, ha⟩
            have hRinter : R ∩ T = ∅ := by
              ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false]
              rintro ⟨hxR, hxT⟩
              have : x ∈ insert a R ∩ T := Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hxR, hxT⟩
              rw [hRT] at this; exact Finset.notMem_empty x this
            rw [(hdum N (unanimity T) a hdom).2 R hRsub hRne, ih ((Finset.subset_insert a R).trans hRN) hRne hRinter, hvi, add_zero]
      exact hzero_S S hSN hSne hST
  intro N v S hSN hSne
  rw [hlin_rep_gen φ hlin N v S hSN hSne, hmerge_eq N v S hSN hSne]
  have h1 : ∀ T ∈ N.powerset.filter Finset.Nonempty,
      φ N (unanimity T) S * dividend v T =
      if (S ∩ T).Nonempty then dividend v T / (((T \ S).card + 1 : ℕ) : ℝ) else 0 := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [hunam_val N T S hT.1 hT.2 hSN hSne]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hTN, _⟩, hST⟩; exact ⟨hTN, hST⟩
  · rintro ⟨hTN, ⟨x, hx⟩⟩; exact ⟨⟨hTN, ⟨x, (Finset.mem_inter.mp hx).2⟩⟩, ⟨x, hx⟩⟩

end UnionShapley

