-- Prove2me | solution 1 for UnionShapley.theorem_16
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:32:18.612019+00:00
-- url     : https://prove2.me/submissions/5721a8ea-8eb6-4638-859a-d788e66e2568

import Theorems.hex_35.hex_6b.Thm_UnionShapley_proposition_8
namespace UnionShapley

/-! ## Helper library: dividends, unanimity games, permutations -/

theorem usl_alt_sum (A : Finset ℕ) (hA : A.Nonempty) :
    ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
  obtain ⟨a, ha⟩ := hA
  rw [← Finset.insert_erase ha, Finset.sum_powerset_insert (Finset.notMem_erase a A),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun R hR => ?_
  have haR : a ∉ R := fun h => Finset.notMem_erase a A (Finset.mem_powerset.mp hR h)
  rw [Finset.card_insert_of_notMem haR, pow_succ]
  ring

/-- Dividend through the marginal contributions of a player `i ∈ T`. -/
theorem usl_dividend_insert (v : Game) (T : Finset ℕ) (i : ℕ) (hi : i ∈ T) :
    dividend v T = ∑ U ∈ (T.erase i).powerset,
      (-1 : ℝ) ^ ((T.erase i).card - U.card) * (v (insert i U) - v U) := by
  unfold dividend
  conv_lhs => rw [← Finset.insert_erase hi]
  rw [Finset.sum_powerset_insert (Finset.notMem_erase i T), ← Finset.sum_add_distrib]
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase i T)]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUs : U ⊆ T.erase i := Finset.mem_powerset.mp hU
  have hiU : i ∉ U := fun h => Finset.notMem_erase i T (hUs h)
  have hle : U.card ≤ (T.erase i).card := Finset.card_le_card hUs
  rw [Finset.card_insert_of_notMem hiU]
  have h1 : (T.erase i).card + 1 - U.card = ((T.erase i).card - U.card) + 1 := by omega
  have h2 : (T.erase i).card + 1 - (U.card + 1) = (T.erase i).card - U.card := by omega
  rw [h1, h2, pow_succ]
  ring

theorem usl_dividend_null (N : Finset ℕ) (v : Game) (i : ℕ) (hnull : IsNullPlayer N v i)
    (T : Finset ℕ) (hTN : T ⊆ N) (hiT : i ∈ T) : dividend v T = 0 := by
  rw [usl_dividend_insert v T i hiT]
  refine Finset.sum_eq_zero fun U hU => ?_
  have hUs : U ⊆ N.erase i :=
    (Finset.mem_powerset.mp hU).trans (Finset.erase_subset_erase i hTN)
  rw [hnull.2 U hUs]; ring

theorem usl_dividend_dummy (N : Finset ℕ) (v : Game) (i : ℕ) (hd : IsDummyPlayer N v i)
    (T : Finset ℕ) (hTN : T ⊆ N) (hiT : i ∈ T) :
    dividend v T = if T = {i} then v {i} else 0 := by
  rw [usl_dividend_insert v T i hiT]
  have hstep : ∀ U ∈ (T.erase i).powerset,
      (-1 : ℝ) ^ ((T.erase i).card - U.card) * (v (insert i U) - v U) =
        v {i} * (-1 : ℝ) ^ ((T.erase i).card - U.card) := by
    intro U hU
    have hUs : U ⊆ N.erase i :=
      (Finset.mem_powerset.mp hU).trans (Finset.erase_subset_erase i hTN)
    rw [hd.2 U hUs]; ring
  rw [Finset.sum_congr rfl hstep, ← Finset.mul_sum]
  split_ifs with hT
  · subst hT; simp
  · have hne : (T.erase i).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he
      apply hT
      rw [← Finset.insert_erase hiT, he]; rfl
    -- reindex by complement inside `T.erase i`
    have : ∑ U ∈ (T.erase i).powerset, (-1 : ℝ) ^ ((T.erase i).card - U.card) =
        ∑ R ∈ (T.erase i).powerset, (-1 : ℝ) ^ R.card := by
      refine Finset.sum_nbij' (fun U => T.erase i \ U) (fun R => T.erase i \ R) ?_ ?_ ?_ ?_ ?_
      · intro U _; simp [Finset.sdiff_subset]
      · intro R _; simp [Finset.sdiff_subset]
      · intro U hU
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hU)
      · intro R hR
        exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hR)
      · intro U hU
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU)]
    rw [this, usl_alt_sum _ hne, mul_zero]

theorem usl_dividend_restrict (N : Finset ℕ) (v : Game) (T : Finset ℕ) (hTN : T ⊆ N) :
    dividend (restrictGame N v) T = dividend v T := by
  unfold dividend restrictGame
  refine Finset.sum_congr rfl fun U hU => ?_
  have hUN : U ⊆ N := (Finset.mem_powerset.mp hU).trans hTN
  simp [Finset.inter_eq_left.mpr hUN]

theorem usl_isNull_unanimity (A M : Finset ℕ) (i : ℕ) (hiM : i ∈ M) (hiA : i ∉ A) :
    IsNullPlayer M (unanimity A) i := by
  refine ⟨hiM, fun U _ => ?_⟩
  have : A ⊆ insert i U ↔ A ⊆ U := by
    constructor
    · intro h x hx
      have := h hx
      rcases Finset.mem_insert.mp this with h1 | h1
      · exact absurd (h1 ▸ hx) hiA
      · exact h1
    · intro h; exact h.trans (Finset.subset_insert i U)
  simp only [unanimity, this]

theorem usl_dividend_unanimity (A T : Finset ℕ) (hA : A.Nonempty) :
    dividend (unanimity A) T = if T = A then 1 else 0 := by
  split_ifs with hTA
  · subst hTA
    unfold dividend unanimity
    rw [Finset.sum_eq_single T]
    · simp [hA]
    · intro U hU hUT
      have hnot : ¬ T ⊆ U := fun h => hUT (Finset.Subset.antisymm (Finset.mem_powerset.mp hU) h)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
  · by_cases hAT : A ⊆ T
    · obtain ⟨i, hiT, hiA⟩ : ∃ i ∈ T, i ∉ A := by
        by_contra hcon
        push Not at hcon
        exact hTA (Finset.Subset.antisymm hcon hAT)
      exact usl_dividend_null T (unanimity A) i (usl_isNull_unanimity A T i hiT hiA) T
        Finset.Subset.rfl hiT
    · unfold dividend unanimity
      refine Finset.sum_eq_zero fun U hU => ?_
      have : ¬ A ⊆ U := fun h => hAT (h.trans (Finset.mem_powerset.mp hU))
      simp [this]

/-- Evaluating a weighted dividend sum on a unanimity game. -/
theorem usl_sum_unanimity (N A : Finset ℕ) (hAN : A ⊆ N) (hA : A.Nonempty)
    (P : Finset ℕ → Prop) [DecidablePred P] (f : Finset ℕ → ℝ) :
    ∑ T ∈ N.powerset.filter P, f T * dividend (unanimity A) T = if P A then f A else 0 := by
  simp_rw [usl_dividend_unanimity A _ hA]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_powerset]
  by_cases h : P A <;> simp [h, hAN]

theorem usl_permGame_unanimity (π : Equiv.Perm ℕ) (A : Finset ℕ) :
    permGame π (unanimity A) = unanimity (A.map π.toEmbedding) := by
  have key : ∀ X : Finset ℕ, (A ⊆ X.map π.symm.toEmbedding ↔ A.map π.toEmbedding ⊆ X) := by
    intro X
    constructor
    · intro h y hy
      simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      have := h ha
      rw [Finset.mem_map_equiv, Equiv.symm_symm] at this
      exact this
    · intro h a ha
      rw [Finset.mem_map_equiv, Equiv.symm_symm]
      exact h (Finset.mem_map_of_mem _ ha)
  unfold permGame unanimity
  congr 1
  funext X
  simp only [Finset.map_nonempty, key]

theorem usl_dividend_permGame (π : Equiv.Perm ℕ) (v : Game) (T : Finset ℕ) :
    dividend (permGame π v) (T.map π.toEmbedding) = dividend v T := by
  unfold dividend permGame
  dsimp only
  rw [Finset.card_map]
  refine Finset.sum_nbij' (fun U => U.map π.symm.toEmbedding) (fun U => U.map π.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro U hU
    simp only [Finset.mem_powerset] at hU ⊢
    intro x hx
    rw [Finset.mem_map_equiv, Equiv.symm_symm] at hx
    have := hU hx
    rw [Finset.mem_map_equiv] at this
    simpa using this
  · intro U hU
    simp only [Finset.mem_powerset] at hU ⊢
    exact Finset.map_subset_map.mpr hU
  · intro U _
    simp [Finset.map_map]
  · intro U _
    simp [Finset.map_map]
  · intro U _
    simp [Finset.card_map]

/-! ### Permutations -/

theorem usl_map_fix (π : Equiv.Perm ℕ) (A : Finset ℕ) (h : ∀ x ∈ A, π x = x) :
    A.map π.toEmbedding = A := by
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [h x hx]; exact hx
  · intro hy; exact ⟨y, hy, h y hy⟩

theorem usl_map_preserve (π : Equiv.Perm ℕ) (K M : Finset ℕ) (hKM : K ⊆ M)
    (hfix : ∀ x, x ∉ K → π x = x) : M.map π.toEmbedding = M := by
  apply Finset.map_eq_of_subset
  intro y hy
  simp only [Finset.mem_map, Equiv.toEmbedding_apply] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  by_cases hxK : x ∈ K
  · by_contra hcon
    have hnot : π x ∉ K := fun h => hcon (hKM h)
    have h2 := hfix (π x) hnot
    have : π x = x := π.injective h2
    exact hnot (by rw [this]; exact hxK)
  · rw [hfix x hxK]; exact hx

theorem usl_exists_perm (X Y : Finset ℕ) (h : X.card = Y.card) :
    ∃ π : Equiv.Perm ℕ, X.map π.toEmbedding = Y ∧ ∀ x, x ∉ X ∪ Y → π x = x := by
  induction hn : (X \ Y).card using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    by_cases hXY : (X \ Y).Nonempty
    · obtain ⟨a, ha⟩ := hXY
      have h1 := Finset.card_sdiff_add_card_inter X Y
      have h2 := Finset.card_sdiff_add_card_inter Y X
      have hcomm : (Y ∩ X).card = (X ∩ Y).card := by rw [Finset.inter_comm]
      have hYX : (Y \ X).Nonempty := by
        rw [← Finset.card_pos]
        have : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      obtain ⟨b, hb⟩ := hYX
      rw [Finset.mem_sdiff] at ha hb
      have hab : a ≠ b := fun e => hb.2 (e ▸ ha.1)
      set X' := X.map (Equiv.swap a b).toEmbedding with hX'
      have hmemX' : ∀ x, x ∈ X' ↔ Equiv.swap a b x ∈ X := by
        intro x; rw [hX', Finset.mem_map_equiv, Equiv.symm_swap]
      have hcardX' : X'.card = Y.card := by rw [hX', Finset.card_map, h]
      have hsub : X' \ Y ⊆ (X \ Y).erase a := by
        intro x hx
        rw [Finset.mem_sdiff, hmemX'] at hx
        have hxa : x ≠ a := by
          rintro rfl; rw [Equiv.swap_apply_left] at hx; exact hb.2 hx.1
        have hxb : x ≠ b := by rintro rfl; exact hx.2 hb.1
        rw [Equiv.swap_apply_of_ne_of_ne hxa hxb] at hx
        exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_sdiff.mpr hx⟩
      have hlt : (X' \ Y).card < n := by
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ha)] at this
        have : 0 < (X \ Y).card := Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr ha⟩
        omega
      obtain ⟨π', hπ'1, hπ'2⟩ := ih _ hlt X' hcardX' rfl
      refine ⟨(Equiv.swap a b).trans π', ?_, ?_⟩
      · rw [Equiv.trans_toEmbedding, ← Finset.map_map, ← hX', hπ'1]
      · intro x hx
        rw [Finset.mem_union, not_or] at hx
        have hxa : x ≠ a := by rintro rfl; exact hx.1 ha.1
        have hxb : x ≠ b := by rintro rfl; exact hx.2 hb.1
        rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        apply hπ'2
        rw [Finset.mem_union, not_or, hmemX', Equiv.swap_apply_of_ne_of_ne hxa hxb]
        exact hx
    · have hsub : X ⊆ Y := by
        intro x hx
        by_contra hy
        exact hXY ⟨x, Finset.mem_sdiff.mpr ⟨hx, hy⟩⟩
      have hEq : X = Y := Finset.eq_of_subset_of_card_le hsub (le_of_eq h.symm)
      subst hEq
      exact ⟨1, usl_map_fix 1 X (fun _ _ => rfl), fun _ _ => rfl⟩

theorem usl_inter_union_sdiff (s t : Finset ℕ) : (s ∩ t) ∪ (s \ t) = s := by
  ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto

theorem usl_exists_perm_pair (N S₀ T₀ S T : Finset ℕ) (hS₀ : S₀ ⊆ N) (hT₀ : T₀ ⊆ N)
    (hS : S ⊆ N) (hT : T ⊆ N) (hcS : S₀.card = S.card) (hcT : T₀.card = T.card)
    (hcI : (S₀ ∩ T₀).card = (S ∩ T).card) :
    ∃ π : Equiv.Perm ℕ, N.map π.toEmbedding = N ∧ S₀.map π.toEmbedding = S ∧
      T₀.map π.toEmbedding = T := by
  obtain ⟨π₁, h₁T, h₁fix⟩ := usl_exists_perm T₀ T hcT
  have h₁N : N.map π₁.toEmbedding = N :=
    usl_map_preserve π₁ (T₀ ∪ T) N (Finset.union_subset hT₀ hT) h₁fix
  set S₁ := S₀.map π₁.toEmbedding with hS₁
  have hS₁N : S₁ ⊆ N := by rw [hS₁, ← h₁N]; exact Finset.map_subset_map.mpr hS₀
  have hcS₁ : S₁.card = S.card := by rw [hS₁, Finset.card_map, hcS]
  have hcI₁ : (S₁ ∩ T).card = (S ∩ T).card := by
    have : S₁ ∩ T = (S₀ ∩ T₀).map π₁.toEmbedding := by rw [Finset.map_inter, ← hS₁, h₁T]
    rw [this, Finset.card_map, hcI]
  obtain ⟨π₂, h₂, h₂fix⟩ := usl_exists_perm (S₁ ∩ T) (S ∩ T) hcI₁
  have hK₂ : (S₁ ∩ T) ∪ (S ∩ T) ⊆ T :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have h₂T : T.map π₂.toEmbedding = T := usl_map_preserve π₂ _ T hK₂ h₂fix
  have h₂N : N.map π₂.toEmbedding = N := usl_map_preserve π₂ _ N (hK₂.trans hT) h₂fix
  have hcD : (S₁ \ T).card = (S \ T).card := by
    have a1 := Finset.card_sdiff_add_card_inter S₁ T
    have a2 := Finset.card_sdiff_add_card_inter S T
    omega
  obtain ⟨π₃, h₃, h₃fix⟩ := usl_exists_perm (S₁ \ T) (S \ T) hcD
  have hK₃N : (S₁ \ T) ∪ (S \ T) ⊆ N :=
    Finset.union_subset (Finset.sdiff_subset.trans hS₁N) (Finset.sdiff_subset.trans hS)
  have h₃N : N.map π₃.toEmbedding = N := usl_map_preserve π₃ _ N hK₃N h₃fix
  have h₃T : ∀ x ∈ T, π₃ x = x := by
    intro x hx
    apply h₃fix
    intro hx'
    rcases Finset.mem_union.mp hx' with h | h <;> exact (Finset.mem_sdiff.mp h).2 hx
  have h₂D : ∀ x ∈ S₁ \ T, π₂ x = x := by
    intro x hx
    apply h₂fix
    intro hx'
    exact (Finset.mem_sdiff.mp hx).2 (hK₂ hx')
  refine ⟨π₁.trans (π₂.trans π₃), ?_, ?_, ?_⟩
  · simp only [Equiv.trans_toEmbedding, ← Finset.map_map, h₁N, h₂N, h₃N]
  · simp only [Equiv.trans_toEmbedding, ← Finset.map_map]
    rw [← hS₁]
    have hsplit : S₁ = (S₁ ∩ T) ∪ (S₁ \ T) := (usl_inter_union_sdiff S₁ T).symm
    rw [hsplit, Finset.map_union, h₂, usl_map_fix π₂ _ h₂D, Finset.map_union, h₃,
      usl_map_fix π₃ _ (fun x hx => h₃T x (Finset.inter_subset_right hx))]
    exact usl_inter_union_sdiff S T
  · simp only [Equiv.trans_toEmbedding, ← Finset.map_map]
    rw [h₁T, h₂T, usl_map_fix π₃ _ h₃T]

/-! ### Consequences of the axioms on unanimity games -/

theorem usl_sym_unanimity (φ : GroupValue) (hsym : GroupSymmetry φ)
    (N S₀ T₀ S T : Finset ℕ) (hS₀ : S₀ ⊆ N) (hT₀ : T₀ ⊆ N)
    (hS : S ⊆ N) (hT : T ⊆ N) (hcS : S₀.card = S.card) (hcT : T₀.card = T.card)
    (hcI : (S₀ ∩ T₀).card = (S ∩ T).card) (hS₀ne : S₀.Nonempty) :
    φ N (unanimity T₀) S₀ = φ N (unanimity T) S := by
  obtain ⟨π, hN, hπS, hπT⟩ := usl_exists_perm_pair N S₀ T₀ S T hS₀ hT₀ hS hT hcS hcT hcI
  rw [hsym N (unanimity T₀) π hN S₀ hS₀ hS₀ne, usl_permGame_unanimity, hπS, hπT]

theorem usl_nullout_unanimity (φ : GroupValue) (hno : GroupNullOut φ)
    (T R : Finset ℕ) (hRT : R ⊆ T) (hR : R.Nonempty) :
    ∀ M : Finset ℕ, T ⊆ M → φ M (unanimity T) R = φ T (unanimity T) R := by
  intro M
  induction hn : (M \ T).card using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    intro hTM
    by_cases hne : (M \ T).Nonempty
    · obtain ⟨i, hi⟩ := hne
      rw [Finset.mem_sdiff] at hi
      have hnull := usl_isNull_unanimity T M i hi.1 hi.2
      have hRs : R ⊆ M.erase i := fun x hx =>
        Finset.mem_erase.mpr ⟨fun e => hi.2 (e ▸ hRT hx), (hRT.trans hTM) hx⟩
      rw [hno M (unanimity T) i R hnull hRs hR, ← φ.is_local]
      have hTM' : T ⊆ M.erase i := fun x hx =>
        Finset.mem_erase.mpr ⟨fun e => hi.2 (e ▸ hx), hTM hx⟩
      refine ih ((M.erase i) \ T).card ?_ (M.erase i) rfl hTM'
      rw [← hn]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (Finset.erase_subset i M)
        Finset.Subset.rfl)]
      exact ⟨i, Finset.mem_sdiff.mpr hi, fun h => by simp at h⟩
    · have : M ⊆ T := by
        intro x hx; by_contra h; exact hne ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩
      rw [Finset.Subset.antisymm this hTM]

theorem usl_dummy_null (φ : GroupValue) (hd : GroupDummyPlayer φ) : GroupNullPlayer φ := by
  intro N v i hnull
  have hvi : v {i} = 0 := by
    have := hnull.2 ∅ (Finset.empty_subset _)
    simpa [v.empty_worth] using this
  have hdum : IsDummyPlayer N v i :=
    ⟨hnull.1, fun T hT => by rw [hnull.2 T hT, hvi, add_zero]⟩
  obtain ⟨h1, h2⟩ := hd N v i hdum
  exact ⟨h1.trans hvi, fun S hS hSne => by rw [h2 S hS hSne, hvi, add_zero]⟩

theorem usl_unanimity_positive (N A : Finset ℕ) (hA : A.Nonempty) :
    IsPositive N (unanimity A) := by
  intro T _
  rw [usl_dividend_unanimity A T hA]
  split_ifs <;> norm_num

theorem usl_dummy_singleton_unanimity (i : ℕ) :
    IsDummyPlayer {i} (unanimity {i}) i := by
  refine ⟨Finset.mem_singleton_self i, fun T hT => ?_⟩
  have : T = ∅ := by simpa using hT
  subst this
  simp [unanimity]

/-- Removing null players (outside `T`) from an assessed coalition in `u_T`. -/
theorem usl_null_reduce (φ : GroupValue) (hnp : GroupNullPlayer φ) (N T : Finset ℕ) :
    ∀ S : Finset ℕ, S ⊆ N → S.Nonempty →
      φ N (unanimity T) S = if (S ∩ T).Nonempty then φ N (unanimity T) (S ∩ T) else 0 := by
  intro S
  induction hn : (S \ T).card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro hSN hSne
    by_cases hd : (S \ T).Nonempty
    · obtain ⟨i, hi⟩ := hd
      rw [Finset.mem_sdiff] at hi
      have hnull := usl_isNull_unanimity T N i (hSN hi.1) hi.2
      by_cases hSi : S = {i}
      · subst hSi
        have : ({i} ∩ T : Finset ℕ) = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty,
            iff_false, not_and]
          rintro rfl; exact hi.2
        rw [this, (hnp N _ i hnull).1]; simp
      · have hS'ne : (S.erase i).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he; apply hSi
          rw [← Finset.insert_erase hi.1, he]; rfl
        have hS'N : S.erase i ⊆ N.erase i := Finset.erase_subset_erase i hSN
        have hSeq : S = insert i (S.erase i) := (Finset.insert_erase hi.1).symm
        have hinter : S.erase i ∩ T = S ∩ T := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨fun e => hi.2 (e ▸ h2), h1⟩, h2⟩
        have hlt : (S.erase i \ T).card < n := by
          rw [← hn]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (Finset.erase_subset i S)
            Finset.Subset.rfl)]
          exact ⟨i, Finset.mem_sdiff.mpr hi, fun h => by simp at h⟩
        rw [hSeq, (hnp N _ i hnull).2 _ hS'N hS'ne, ← hSeq,
          ih _ hlt (S.erase i) rfl ((Finset.erase_subset i S).trans hSN) hS'ne, hinter]
    · have hST : S ⊆ T := by
        intro x hx; by_contra h; exact hd ⟨x, Finset.mem_sdiff.mpr ⟨hx, h⟩⟩
      have : S ∩ T = S := Finset.inter_eq_left.mpr hST
      rw [this, if_pos hSne]

theorem usl_canonical (φ : GroupValue) (hsym : GroupSymmetry φ) (hno : GroupNullOut φ)
    (T R : Finset ℕ) (hRT : R ⊆ T) (hR : R.Nonempty) :
    φ T (unanimity T) R =
      φ (Finset.range T.card) (unanimity (Finset.range T.card)) (Finset.range R.card) := by
  have hcard : R.card ≤ T.card := Finset.card_le_card hRT
  have hR0 : Finset.range R.card ⊆ Finset.range T.card := Finset.range_subset_range.mpr hcard
  have hR0ne : (Finset.range R.card).Nonempty := by
    rw [Finset.nonempty_range_iff]; exact Finset.card_ne_zero.mpr hR
  set M := T ∪ Finset.range T.card
  rw [← usl_nullout_unanimity φ hno T R hRT hR M Finset.subset_union_left,
    ← usl_nullout_unanimity φ hno _ _ hR0 hR0ne M Finset.subset_union_right]
  apply usl_sym_unanimity φ hsym M R T _ _ (hRT.trans Finset.subset_union_left)
    Finset.subset_union_left (hR0.trans Finset.subset_union_right) Finset.subset_union_right
  · simp
  · simp
  · rw [Finset.inter_eq_left.mpr hRT, Finset.inter_eq_left.mpr hR0]; simp
  · exact hR

theorem usl_null_dummy (N : Finset ℕ) (v : Game) (i : ℕ) (hnull : IsNullPlayer N v i) :
    IsDummyPlayer N v i ∧ v {i} = 0 := by
  have hvi : v {i} = 0 := by
    have := hnull.2 ∅ (Finset.empty_subset _)
    simpa [v.empty_worth] using this
  exact ⟨⟨hnull.1, fun T hT => by rw [hnull.2 T hT, hvi, add_zero]⟩, hvi⟩

end UnionShapley
open UnionShapley in
theorem solution (φ : GroupValue) :
    (GroupLinearity φ ∧ GroupSymmetry φ ∧ DummifyingPlayer φ ∧
      WeakMonotonicity φ ∧ GroupNullOut φ) ↔ IsSynergySemivalue φ := by
  classical
  constructor
  · rintro ⟨hlin, hsym, hdf, hmono, hno⟩
    refine ⟨fun t s => φ (Finset.range t) (unanimity (Finset.range t)) (Finset.range s),
      ⟨?_, ?_⟩, ?_⟩
    · show φ (Finset.range 1) (unanimity (Finset.range 1)) (Finset.range 1) = 1
      rw [Finset.range_one, (hdf {0} _ 0 (usl_dummy_singleton_unanimity 0)).1]
      simp [unanimity]
    · intro t q hq hqt
      apply hmono _ _ _ (Finset.range_subset_range.mpr hqt)
        (Finset.nonempty_range_iff.mpr (by omega))
      apply usl_unanimity_positive
      exact Finset.nonempty_range_iff.mpr (by omega)
    · intro N v S hS hSne
      obtain ⟨p8, hp8⟩ := (proposition_8 φ).mp ⟨hlin, hsym⟩ N
      have hcoef : ∀ T : Finset ℕ, T ⊆ N → T.Nonempty →
          φ N (unanimity T) S = p8 S.card T.card (S ∩ T).card := by
        intro T hT hTne
        rw [hp8 _ S hS hSne, usl_sum_unanimity N T hT hTne Finset.Nonempty, if_pos hTne]
      rw [hp8 v S hS hSne, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T hT => ?_
      rw [Finset.mem_powerset] at hT
      by_cases hST : S ⊆ T
      · have hTne : T.Nonempty := hSne.mono hST
        rw [if_pos hTne, if_pos hST, ← hcoef T hT hTne,
          usl_nullout_unanimity φ hno T S hST hSne N hT,
          usl_canonical φ hsym hno T S hST hSne]
      · rw [if_neg hST]
        split_ifs with hTne
        · obtain ⟨i, hiS, hiT⟩ : ∃ i ∈ S, i ∉ T := by
            by_contra hcon; push Not at hcon; exact hST hcon
          have hnull := usl_isNull_unanimity T N i (hS hiS) hiT
          obtain ⟨hdm, hvi⟩ := usl_null_dummy N _ i hnull
          have hzero : φ N (unanimity T) S = 0 := by
            by_cases hSi : S = {i}
            · rw [hSi, (hdf N _ i hdm).1, hvi]
            · have hS'ne : (S.erase i).Nonempty := by
                rw [Finset.nonempty_iff_ne_empty]
                intro he; apply hSi
                rw [← Finset.insert_erase hiS, he]; rfl
              rw [← Finset.insert_erase hiS]
              exact (hdf N _ i hdm).2 _ (Finset.erase_subset_erase i hS) hS'ne
          rw [← hcoef T hT hTne, hzero, zero_mul]
        · rfl
  · rintro ⟨p, ⟨hp11, hpnn⟩, hrep⟩
    have hLS : GroupLinearity φ ∧ GroupSymmetry φ := by
      refine (proposition_8 φ).mpr fun N => ?_
      refine ⟨fun s t q => if q = s then p t s else 0, fun v S hS hSne => ?_⟩
      rw [hrep N v S hS hSne, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun T _ => ?_
      have hiff : (S ∩ T).card = S.card ↔ S ⊆ T := by
        constructor
        · intro h
          have := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (le_of_eq h.symm)
          exact Finset.inter_eq_left.mp this
        · intro h; rw [Finset.inter_eq_left.mpr h]
      by_cases hST : S ⊆ T
      · rw [if_pos hST, if_pos (hSne.mono hST)]
        show _ = (if (S ∩ T).card = S.card then p T.card S.card else 0) * _
        rw [if_pos (hiff.mpr hST)]
      · rw [if_neg hST]
        split_ifs
        · show 0 = (if (S ∩ T).card = S.card then p T.card S.card else 0) * _
          rw [if_neg (fun h => hST (hiff.mp h)), zero_mul]
        · rfl
    refine ⟨hLS.1, hLS.2, ?_, ?_, ?_⟩
    · intro N v i hd
      have hiN := hd.1
      refine ⟨?_, fun S hS hSne => ?_⟩
      · rw [hrep N v {i} (Finset.singleton_subset_iff.mpr hiN) (Finset.singleton_nonempty i)]
        rw [Finset.sum_eq_single {i}]
        · rw [usl_dividend_dummy N v i hd {i} (Finset.singleton_subset_iff.mpr hiN)
            (Finset.mem_singleton_self i), if_pos rfl]
          simp [hp11]
        · intro T hT hTi
          rw [Finset.mem_filter, Finset.mem_powerset] at hT
          rw [usl_dividend_dummy N v i hd T hT.1 (Finset.singleton_subset_iff.mp hT.2),
            if_neg hTi, mul_zero]
        · intro h
          exfalso; apply h
          simp [hiN]
      · have hSN : S ⊆ N := hS.trans (Finset.erase_subset i N)
        rw [hrep N v _ (Finset.insert_subset hiN hSN) (Finset.insert_nonempty i S)]
        refine Finset.sum_eq_zero fun T hT => ?_
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        have hiT : i ∈ T := hT.2 (Finset.mem_insert_self i S)
        have hTi : T ≠ {i} := by
          intro h
          obtain ⟨x, hx⟩ := hSne
          have hxT : x ∈ T := hT.2 (Finset.mem_insert_of_mem hx)
          rw [h, Finset.mem_singleton] at hxT
          exact (Finset.mem_erase.mp (hS hx)).1 hxT
        rw [usl_dividend_dummy N v i hd T hT.1 hiT, if_neg hTi, mul_zero]
    · intro N v S hS hSne hpos
      rw [hrep N v S hS hSne]
      refine Finset.sum_nonneg fun T hT => ?_
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      exact mul_nonneg (hpnn _ _ (Finset.card_pos.mpr hSne)
        (Finset.card_le_card hT.2)) (hpos T hT.1)
    · intro N v i S hnull hS hSne
      have hSN : S ⊆ N := hS.trans (Finset.erase_subset i N)
      rw [hrep N v S hSN hSne, hrep _ _ S hS hSne]
      symm
      rw [Finset.sum_congr rfl fun T hT => by
        rw [usl_dividend_restrict _ v T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]]
      apply Finset.sum_subset
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
        exact ⟨hT.1.trans (Finset.erase_subset i N), hT.2⟩
      · intro T hT hT'
        rw [Finset.mem_filter, Finset.mem_powerset] at hT hT'
        have hiT : i ∈ T := by
          by_contra hiT
          apply hT'
          refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun e => hiT (e ▸ hx), hT.1 hx⟩, hT.2⟩
        rw [usl_dividend_null N v i hnull T hT.1 hiT, mul_zero]
