-- Prove2me | solution 1 for UnionShapley.proposition_6
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T09:04:46.724968+00:00
-- url     : https://prove2.me/submissions/cc5fc15c-4a21-437b-a05e-cae5f796a06a

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 6, both characterizations. -/
theorem _root_.solution :
    UniqueValue unionShapley (fun φ => IsPotential φ ∧ SingletonEfficiency φ) ∧
    UniqueValue unionShapley (fun φ => GroupBalancedContributions φ ∧ SingletonEfficiency φ) := by
  have hdiv_res : ∀ (M T : Finset ℕ) (v : Game), T ⊆ M →
      dividend (restrictGame M v) T = dividend v T := by
    intro M T v hTM
    unfold dividend restrictGame
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUM : U ⊆ M := (Finset.mem_powerset.mp hU).trans hTM
    simp [Finset.inter_eq_left.mpr hUM]
  have hres_sub : ∀ (M₁ M₂ : Finset ℕ) (v : Game), M₁ ⊆ M₂ →
      restrictGame M₁ (restrictGame M₂ v) = restrictGame M₁ v := by
    intro M₁ M₂ v h
    cases v
    simp only [restrictGame, Game.mk.injEq]
    funext T
    congr 1
    ext x
    simp only [Finset.mem_inter]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, h h2⟩⟩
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
  have hus_pot : IsPotential unionShapley := by
    refine ⟨fun N v => ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T / T.card, ?_, ?_⟩
    · intro v
      have : (∅ : Finset ℕ).powerset.filter Finset.Nonempty = ∅ := by
        ext T; simp [Finset.nonempty_iff_ne_empty]
      dsimp only; rw [this, Finset.sum_empty]
    · intro N v S hSN hSne
      unfold unionShapley GroupValue.ofFormula
      dsimp only
      have hsub : (N \ S).powerset.filter Finset.Nonempty ⊆ N.powerset.filter Finset.Nonempty := by
        intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact ⟨hT.1.trans Finset.sdiff_subset, hT.2⟩
      have hsdiff : (N.powerset.filter Finset.Nonempty) \ ((N \ S).powerset.filter Finset.Nonempty) =
          N.powerset.filter (fun T => (S ∩ T).Nonempty) := by
        ext T
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨hTN, _⟩, hnot⟩
          refine ⟨hTN, ?_⟩
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          apply hnot
          refine ⟨?_, ?_⟩
          · intro x hx
            rw [Finset.mem_sdiff]
            refine ⟨hTN hx, fun hxS => ?_⟩
            have : x ∈ S ∩ T := Finset.mem_inter.mpr ⟨hxS, hx⟩
            rw [hemp] at this
            exact Finset.notMem_empty x this
          · by_contra hTne
            rw [Finset.not_nonempty_iff_eq_empty] at hTne
            exact hnot ⟨by rw [hTne]; exact Finset.empty_subset _, by exact absurd hTne (Finset.nonempty_iff_ne_empty.mp ‹T.Nonempty›)⟩
        · rintro ⟨hTN, ⟨x, hx⟩⟩
          rw [Finset.mem_inter] at hx
          refine ⟨⟨hTN, ⟨x, hx.2⟩⟩, fun ⟨hTns, _⟩ => ?_⟩
          exact (Finset.mem_sdiff.mp (hTns hx.2)).2 hx.1
      have hsum1 : ∑ T ∈ (N \ S).powerset.filter Finset.Nonempty, dividend (restrictGame (N \ S) v) T / T.card =
          ∑ T ∈ (N \ S).powerset.filter Finset.Nonempty, dividend (restrictGame N v) T / T.card := by
        refine Finset.sum_congr rfl fun T hT => ?_
        have hTns : T ⊆ N \ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        rw [hdiv_res (N \ S) T v hTns, hdiv_res N T v (hTns.trans Finset.sdiff_subset)]
      rw [hsum1, ← Finset.sum_sdiff hsub, hsdiff]
      ring
  have hus_eff : SingletonEfficiency unionShapley := by
    intro N v
    unfold unionShapley GroupValue.ofFormula
    dsimp only
    have h1 : ∀ i ∈ N, ∑ T ∈ N.powerset.filter (fun T => ({i} ∩ T).Nonempty),
        dividend (restrictGame N v) T / (T.card : ℝ) =
        ∑ T ∈ N.powerset.filter (fun T => i ∈ T), dividend v T / (T.card : ℝ) := by
      intro i _
      refine Finset.sum_congr ?_ fun T hT => ?_
      · ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
        constructor
        · rintro ⟨hTN, ⟨x, hx⟩⟩
          rw [Finset.mem_inter, Finset.mem_singleton] at hx
          exact ⟨hTN, hx.1 ▸ hx.2⟩
        · rintro ⟨hTN, hiT⟩
          exact ⟨hTN, ⟨i, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self i, hiT⟩⟩⟩
      · rw [hdiv_res N T v (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ T ∈ N.powerset,
        (∑ i ∈ N, if i ∈ T then dividend v T / (T.card : ℝ) else 0) =
        if T = ∅ then 0 else dividend v T := by
      intro T hT
      have hTN : T ⊆ N := Finset.mem_powerset.mp hT
      rw [← Finset.sum_filter]
      have hfilt : N.filter (fun i => i ∈ T) = T := by
        ext i; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTN h, h⟩⟩
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      by_cases hTe : T = ∅
      · simp [hTe]
      · have hpos : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hTe))
        rw [if_neg hTe, mul_div_cancel₀ _ hpos]
    rw [Finset.sum_congr rfl h2]
    have hdiv0 : dividend v ∅ = 0 := by
      simp [dividend, v.empty_worth]
    have h3 : ∀ T ∈ N.powerset, (if T = ∅ then (0 : ℝ) else dividend v T) = dividend v T := by
      intro T _
      split_ifs with h
      · rw [h, hdiv0]
      · rfl
    rw [Finset.sum_congr rfl h3, hmob v N]
  have hpot_to_bc : ∀ φ : GroupValue, IsPotential φ → GroupBalancedContributions φ := by
    intro φ ⟨f, hf0, hf⟩ N v S T hSN hTN
    have hge : ∀ (M : Finset ℕ) (w : Game) (R : Finset ℕ), R ⊆ M →
        groupEval φ M w R = f M (restrictGame M w) - f (M \ R) (restrictGame (M \ R) w) := by
      intro M w R hRM
      unfold groupEval
      split_ifs with hR
      · exact hf M w R hRM hR
      · rw [Finset.not_nonempty_iff_eq_empty] at hR
        rw [hR, Finset.sdiff_empty, sub_self]
    rw [hge N v S hSN, hge N v T hTN,
        hge (N \ T) (restrictGame (N \ T) v) (S \ T) (Finset.sdiff_subset_sdiff hSN (Finset.Subset.refl T)),
        hge (N \ S) (restrictGame (N \ S) v) (T \ S) (Finset.sdiff_subset_sdiff hTN (Finset.Subset.refl S))]
    rw [hres_sub (N \ T) (N \ T) v (Finset.Subset.refl _),
        hres_sub (N \ S) (N \ S) v (Finset.Subset.refl _),
        hres_sub ((N \ T) \ (S \ T)) (N \ T) v Finset.sdiff_subset,
        hres_sub ((N \ S) \ (T \ S)) (N \ S) v Finset.sdiff_subset]
    have hset : (N \ T) \ (S \ T) = (N \ S) \ (T \ S) := by
      ext x; simp only [Finset.mem_sdiff]; tauto
    rw [hset]
    ring
  have hus_bc : GroupBalancedContributions unionShapley := hpot_to_bc unionShapley hus_pot
  have huniq_bc : ∀ φ : GroupValue, GroupBalancedContributions φ ∧ SingletonEfficiency φ →
      SameGroupValue φ unionShapley := by
    intro φ ⟨hbc, heff⟩
    have hmain : ∀ n : ℕ, ∀ (N : Finset ℕ) (v : Game) (S : Finset ℕ),
        N.card = n → S ⊆ N → S.Nonempty → φ N v S = unionShapley N v S := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro N v S hcard hSN hSne
        have hge_eq : ∀ (M : Finset ℕ) (w : Game) (R : Finset ℕ),
            M.card < n → R ⊆ M → groupEval φ M w R = groupEval unionShapley M w R := by
          intro M w R hlt hRM
          unfold groupEval
          split_ifs with hR
          · exact ih M.card hlt M w R rfl hRM hR
          · rfl
        have hsing : ∀ i ∈ N, φ N v {i} = unionShapley N v {i} := by
          intro i hi
          have hdiff : ∀ j ∈ N, φ N v {i} - φ N v {j} = unionShapley N v {i} - unionShapley N v {j} := by
            intro j hj
            have h1 := hbc N v {i} {j} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_subset_iff.mpr hj)
            have h2 := hus_bc N v {i} {j} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_subset_iff.mpr hj)
            have hgi : groupEval φ N v {i} = φ N v {i} := by simp [groupEval]
            have hgj : groupEval φ N v {j} = φ N v {j} := by simp [groupEval]
            have hugi : groupEval unionShapley N v {i} = unionShapley N v {i} := by simp [groupEval]
            have hugj : groupEval unionShapley N v {j} = unionShapley N v {j} := by simp [groupEval]
            have hlt_j : (N \ {j}).card < n := by
              rw [← hcard, Finset.sdiff_singleton_eq_erase]
              exact Finset.card_erase_lt_of_mem hj
            have hlt_i : (N \ {i}).card < n := by
              rw [← hcard, Finset.sdiff_singleton_eq_erase]
              exact Finset.card_erase_lt_of_mem hi
            have he1 := hge_eq (N \ {j}) (restrictGame (N \ {j}) v) ({i} \ {j}) hlt_j
              (Finset.sdiff_subset_sdiff (Finset.singleton_subset_iff.mpr hi) (Finset.Subset.refl _))
            have he2 := hge_eq (N \ {i}) (restrictGame (N \ {i}) v) ({j} \ {i}) hlt_i
              (Finset.sdiff_subset_sdiff (Finset.singleton_subset_iff.mpr hj) (Finset.Subset.refl _))
            linarith
          have hsum := Finset.sum_congr (rfl : N = N) hdiff
          simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
          rw [heff N v, hus_eff N v] at hsum
          have hpos : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, hi⟩)
          have hmul : (N.card : ℝ) * φ N v {i} = (N.card : ℝ) * unionShapley N v {i} := by linarith
          exact mul_left_cancel₀ hpos hmul
        obtain ⟨i, hiS⟩ := hSne
        have hiN : i ∈ N := hSN hiS
        have h1 := hbc N v S {i} hSN (Finset.singleton_subset_iff.mpr hiN)
        have h2 := hus_bc N v S {i} hSN (Finset.singleton_subset_iff.mpr hiN)
        have hi_sdiff : ({i} : Finset ℕ) \ S = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
          exact hiS
        have hlt_i : (N \ {i}).card < n := by
          rw [← hcard, Finset.sdiff_singleton_eq_erase]
          exact Finset.card_erase_lt_of_mem hiN
        have he1 := hge_eq (N \ {i}) (restrictGame (N \ {i}) v) (S \ {i}) hlt_i
          (Finset.sdiff_subset_sdiff hSN (Finset.Subset.refl _))
        have hgs : groupEval φ N v S = φ N v S := by unfold groupEval; rw [if_pos ⟨i, hiS⟩]
        have hugs : groupEval unionShapley N v S = unionShapley N v S := by unfold groupEval; rw [if_pos ⟨i, hiS⟩]
        have hgi : groupEval φ N v {i} = φ N v {i} := by simp [groupEval]
        have hugi : groupEval unionShapley N v {i} = unionShapley N v {i} := by simp [groupEval]
        have hge0 : groupEval φ (N \ S) (restrictGame (N \ S) v) ({i} \ S) = 0 := by
          rw [hi_sdiff]; simp [groupEval]
        have huge0 : groupEval unionShapley (N \ S) (restrictGame (N \ S) v) ({i} \ S) = 0 := by
          rw [hi_sdiff]; simp [groupEval]
        have hsi := hsing i hiN
        linarith
    intro N v S hSN hSne
    exact hmain N.card N v S rfl hSN hSne
  refine ⟨⟨⟨hus_pot, hus_eff⟩, fun φ ⟨hp, he⟩ => huniq_bc φ ⟨hpot_to_bc φ hp, he⟩⟩,
          ⟨⟨hus_bc, hus_eff⟩, huniq_bc⟩⟩

end UnionShapley

