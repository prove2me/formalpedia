-- Prove2me | solution 1 for MatchingNearLinear.Glauber.low_degree_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:56:45.821991+00:00
-- url     : https://prove2.me/submissions/cabab895-aaab-4f0a-a20b-006cc4e8520f

import Definitions.hex_19.hex_f6.Def_MatchingNearLinear_Glauber_SubsetLaws

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace MatchingNearLinear.Glauber

private theorem variation_of_subset {α : Type*} [DecidableEq α]
    (P : Finset α → Prop) (down : ∀ {S T}, P S → T ⊆ S → P T)
    (f : (S : Finset α) → P S → ℝ) (c : ℝ)
    (edge : ∀ S i (hS : P S) (hI : P (insert i S)),
      i ∉ S → |f (insert i S) hI - f S hS| ≤ c)
    (T : Finset α) (hT : P T) (D : Finset α)
    (hD : Disjoint D T) (hU : P (D ∪ T)) :
    |f (D ∪ T) hU - f T hT| ≤ (D.card : ℝ) * c := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    have hsub : D ∪ T ⊆ insert i D ∪ T := by grind
    have hbase := down hU hsub
    have hdis : Disjoint D T := by
      rw [Finset.disjoint_left] at hD ⊢
      exact fun x hx => hD (Finset.mem_insert_of_mem hx)
    have hit : i ∉ T := fun h => Finset.disjoint_left.mp hD (Finset.mem_insert_self i D) h
    have heq : insert i (D ∪ T) = insert i D ∪ T := by grind
    have hstep := edge (D ∪ T) i hbase (heq.symm ▸ hU) (by simp [hi, hit])
    have hstep₂ : |f (insert i D ∪ T) hU - f (D ∪ T) hbase| ≤ c := by
      simpa only [heq] using hstep
    calc
      _ ≤ |f (insert i D ∪ T) hU - f (D ∪ T) hbase| +
          |f (D ∪ T) hbase - f T hT| := abs_sub_le _ _ _
      _ ≤ c + (D.card : ℝ) * c := add_le_add hstep₂ (ih hdis hbase)
      _ = ((insert i D).card : ℝ) * c := by rw [Finset.card_insert_of_notMem hi]; push_cast; ring

private theorem variation {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) (down : ∀ {S T}, P S → T ⊆ S → P T)
    (f : (S : Finset α) → P S → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (edge : ∀ S i (hS : P S) (hI : P (insert i S)),
      i ∉ S → |f (insert i S) hI - f S hS| ≤ c)
    (S T : Finset α) (hS : P S) (hT : P T) :
    |f S hS - f T hT| ≤ (Fintype.card α : ℝ) * c := by
  have hI : P (S ∩ T) := down hS Finset.inter_subset_left
  have hSU : (S \ T) ∪ S ∩ T = S := Finset.sdiff_union_inter S T
  have hTU : (T \ S) ∪ S ∩ T = T := by
    rw [Finset.inter_comm]; exact Finset.sdiff_union_inter T S
  have hSd : Disjoint (S \ T) (S ∩ T) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hTd : Disjoint (T \ S) (S ∩ T) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hSTd : Disjoint (S \ T) (T \ S) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff]; tauto
  have h₁ : |f S hS - f (S ∩ T) hI| ≤ ((S \ T).card : ℝ) * c := by
    simpa only [hSU] using variation_of_subset P down f c edge (S ∩ T) hI _ hSd (hSU.symm ▸ hS)
  have h₂ : |f (S ∩ T) hI - f T hT| ≤ ((T \ S).card : ℝ) * c := by
    rw [abs_sub_comm]
    simpa only [hTU] using variation_of_subset P down f c edge (S ∩ T) hI _ hTd (hTU.symm ▸ hT)
  have hcard : (S \ T).card + (T \ S).card ≤ Fintype.card α := by
    rw [← Finset.card_union_of_disjoint hSTd]
    exact Finset.card_le_univ _
  calc
    _ ≤ _ := abs_sub_le (f S hS) (f (S ∩ T) hI) (f T hT)
    _ ≤ _ := add_le_add h₁ h₂
    _ = (((S \ T).card + (T \ S).card : ℕ) : ℝ) * c := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc

private theorem paired_square {w v κ x y : ℝ} (hw : 0 < w) (hv : 0 ≤ v)
    (hr : v ≤ κ * w) :
    v * (x - y)^2 ≤ (1 + κ) * (v * x^2 + w * y^2) := by
  have hcs : v * (x - y)^2 ≤ (1 + v / w) * (v * x^2 + w * y^2) := by
    apply le_of_mul_le_mul_right _ hw
    calc
      v * (x - y)^2 * w ≤ v * (x - y)^2 * w + (v * x + w * y)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = ((1 + v / w) * (v * x^2 + w * y^2)) * w := by
        field_simp
        ring
  exact hcs.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ((div_le_iff₀ hw).2 hr) 1) (by positivity))

private theorem pinMass_pos {N : ℕ} {p : Config N → ℝ} (hp : IsSubsetLaw p)
    {τ : Config N} (hτ : 0 < p τ) : 0 < pinMass p τ := by
  apply hτ.trans_le
  unfold pinMass
  apply Finset.single_le_sum (f := fun S => if τ ⊆ S then p S else 0) ?_ (mem_univ τ) |>.trans_eq'
  · simp
  · intro S _
    split_ifs <;> [exact hp.1 _; exact le_rfl]

private theorem pin_pos_iff {N : ℕ} {p : Config N → ℝ} {τ T : Config N}
    (hm : 0 < pinMass p τ) :
    0 < positivePin p τ T ↔ Disjoint τ T ∧ 0 < p (τ ∪ T) := by
  classical
  by_cases hd : Disjoint τ T <;> simp [positivePin, hd, div_pos_iff_of_pos_right hm]

private theorem sum_pin {N : ℕ} (p : Config N → ℝ) (τ : Config N)
    (a : Config N → ℝ) :
    (∑ T, positivePin p τ T * a T) =
      (∑ S ∈ univ.filter (τ ⊆ ·), p S * a (S \ τ)) / pinMass p τ := by
  classical
  calc
    _ = ∑ T ∈ univ.filter (Disjoint τ), (p (τ ∪ T) * a T) / pinMass p τ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : Disjoint τ T <;> simp [positivePin, h, div_mul_eq_mul_div]
    _ = ∑ S ∈ univ.filter (τ ⊆ ·), (p S * a (S \ τ)) / pinMass p τ := by
      apply Finset.sum_bij (fun T _ => τ ∪ T)
      · intro T _
        simp
      · intro T hT U hU eq
        simp only [mem_filter, mem_univ, true_and] at hT hU
        have ht : (τ ∪ T) \ τ = T := by
          ext i; simp only [mem_sdiff, mem_union]; grind [Finset.disjoint_left]
        have hu : (τ ∪ U) \ τ = U := by
          ext i; simp only [mem_sdiff, mem_union]; grind [Finset.disjoint_left]
        rw [← ht, ← hu, eq]
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS
        refine ⟨S \ τ, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and, Finset.disjoint_left, mem_sdiff]
          tauto
        · ext i; simp only [mem_union, mem_sdiff]; grind [Finset.Subset.antisymm]
      · intro T hT
        simp only [mem_filter, mem_univ, true_and] at hT
        have ht : (τ ∪ T) \ τ = T := by
          ext i; simp only [mem_sdiff, mem_union]; grind [Finset.disjoint_left]
        rw [ht]
    _ = _ := by rw [Finset.sum_div]

private theorem pin_probability {N : ℕ} {p : Config N → ℝ} (hp : IsSubsetLaw p)
    {τ : Config N} (hτ : 0 < p τ) : IsSubsetLaw (positivePin p τ) := by
  classical
  constructor
  · intro T
    unfold positivePin
    split_ifs
    · exact div_nonneg (hp.1 _) (pinMass_pos hp hτ).le
    · exact le_rfl
  · calc
      (∑ T, positivePin p τ T) = pinMass p τ / pinMass p τ := by
        simpa [Finset.sum_filter, pinMass] using sum_pin p τ (fun _ => 1)
      _ = 1 := div_self (pinMass_pos hp hτ).ne'

private theorem pin_marginal {N : ℕ} (p : Config N → ℝ) {τ : Config N}
    {i : Fin N} (hi : i ∉ τ) :
    marginal (positivePin p τ) i = pinMass p (insert i τ) / pinMass p τ := by
  classical
  unfold marginal
  rw [sum_pin]
  congr 1
  rw [Finset.sum_filter]
  unfold pinMass
  apply Finset.sum_congr rfl
  intro S _
  by_cases hs : τ ⊆ S <;> by_cases hsi : i ∈ S <;>
    simp [indicator, hs, hsi, hi, Finset.insert_subset_iff]

private theorem sum_supportMass {N : ℕ} {p : Config N → ℝ} (hp : IsSubsetLaw p) :
    (∑ S : Support p, supportMass p S) = 1 := by
  classical
  calc
    _ = ∑ S ∈ univ.filter (fun S => 0 < p S), p S := by
      symm
      apply Finset.sum_subtype
      simp
    _ = ∑ S, p S := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs with h
      · rfl
      · exact (le_antisymm (le_of_not_gt h) (hp.1 S)).symm
    _ = 1 := hp.2

private theorem pin_downward {N : ℕ} {p : Config N → ℝ} (hp : IsSubsetLaw p)
    (hd : DownwardClosed p) {τ : Config N} (hτ : 0 < p τ) :
    DownwardClosed (positivePin p τ) := by
  intro S T hS hTS
  have hm := pinMass_pos hp hτ
  obtain ⟨hdis, hpos⟩ := (pin_pos_iff hm).1 hS
  exact (pin_pos_iff hm).2 ⟨Disjoint.mono_right hTS hdis, hd _ _ hpos (by grind)⟩

private theorem normTwo_sq {α : Type} [Fintype α] {w : α → ℝ}
    (hw : ∀ x, 0 ≤ w x) (f : α → ℝ) :
    (normTwo w f)^2 = ∑ x, w x * (f x)^2 := by
  apply Real.sq_sqrt
  exact Finset.sum_nonneg (fun x _ => mul_nonneg (hw x) (sq_nonneg _))

private theorem normInfinity_apply {α : Type} [Fintype α] (f : α → ℝ) (x : α) :
    |f x| ≤ normInfinity f :=
  le_csSup (Set.finite_range _).bddAbove ⟨x, rfl⟩

private theorem anchor {α : Type} [Fintype α] [Nonempty α] {w : α → ℝ}
    (hw : ∀ x, 0 < w x) (hn : ∑ x, w x = 1) (f : α → ℝ) :
    ∃ x, |f x| ≤ normTwo w f := by
  classical
  by_contra! h
  have hnorm : 0 ≤ normTwo w f := Real.sqrt_nonneg _
  have hlt : (∑ x, w x * (normTwo w f)^2) < ∑ x, w x * (f x)^2 := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro x _
    apply mul_lt_mul_of_pos_left _ (hw x)
    rw [← sq_abs (f x)]
    nlinarith [mul_pos (sub_pos.mpr (h x)) (show 0 < |f x| + normTwo w f by linarith [h x])]
  rw [← Finset.sum_mul, hn, one_mul, ← normTwo_sq (fun x => (hw x).le)] at hlt
  exact (lt_irrefl _ hlt)

private theorem polynomial_constant {N : ℕ} {p : Config N → ℝ}
    {f : Support p → ℝ} (hf : f ∈ polynomialSpace p 0) :
    ∀ S T, f S = f T := by
  classical
  unfold polynomialSpace at hf
  refine Submodule.span_induction (p := fun f _ => ∀ S T, f S = f T) ?_ ?_ ?_ ?_ hf
  · rintro f ⟨A, hA, rfl⟩ S T
    have : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hA)
    simp [this]
  · intro S T
    rfl
  · intro f g _ _ hf hg S T
    simp only [Pi.add_apply, hf S T, hg S T]
  · intro r f _ hf S T
    simp only [Pi.smul_apply, hf S T]

section Edges

variable {N : ℕ} {p : Config N → ℝ} {τ : Config N} {i : Fin N}

private theorem insertion_pos (hp : IsSubsetLaw p) (hτ : 0 < p τ)
    (hi : i ∉ τ) (hτi : 0 < p (insert i τ)) (T : Support (positivePin p (insert i τ))) :
    0 < positivePin p τ (insert i T.val) := by
  obtain ⟨hd, hpos⟩ := (pin_pos_iff (pinMass_pos hp hτi)).1 T.property
  apply (pin_pos_iff (pinMass_pos hp hτ)).2
  constructor
  · rw [Finset.disjoint_left] at hd ⊢
    simp only [mem_insert] at hd ⊢
    grind
  · rwa [show τ ∪ insert i T.val = insert i τ ∪ T.val by grind]

private theorem omit_pos (hp : IsSubsetLaw p) (hd : DownwardClosed p) (hτ : 0 < p τ)
    (hi : i ∉ τ) (hτi : 0 < p (insert i τ)) (T : Support (positivePin p (insert i τ))) :
    0 < positivePin p τ T.val :=
  pin_downward hp hd hτ _ _ (insertion_pos hp hτ hi hτi T) (Finset.subset_insert _ _)

private theorem residual_notMem (hp : IsSubsetLaw p)
    (hτi : 0 < p (insert i τ)) (T : Support (positivePin p (insert i τ))) : i ∉ T.val :=
  fun h => Finset.disjoint_left.mp ((pin_pos_iff (pinMass_pos hp hτi)).1 T.property).1
    (Finset.mem_insert_self i τ) h

private theorem residual_pos (hp : IsSubsetLaw p) (hτ : 0 < p τ)
    (hτi : 0 < p (insert i τ)) {T : Config N} (hiT : i ∉ T)
    (hIT : 0 < positivePin p τ (insert i T)) :
    0 < positivePin p (insert i τ) T := by
  obtain ⟨hdis, hpos⟩ := (pin_pos_iff (pinMass_pos hp hτ)).1 hIT
  have heq : τ ∪ insert i T = insert i τ ∪ T := by grind
  apply (pin_pos_iff (pinMass_pos hp hτi)).2
  refine ⟨?_, heq ▸ hpos⟩
  rw [Finset.disjoint_left] at hdis ⊢
  simp only [mem_insert] at hdis ⊢
  grind

variable (hp : IsSubsetLaw p) (hd : DownwardClosed p) (hτ : 0 < p τ)
  (hi : i ∉ τ) (hτi : 0 < p (insert i τ))

private def includeEdge (T : Support (positivePin p (insert i τ))) : Support (positivePin p τ) :=
  ⟨insert i T.val, insertion_pos hp hτ hi hτi T⟩

private def omitEdge (T : Support (positivePin p (insert i τ))) : Support (positivePin p τ) :=
  ⟨T.val, omit_pos hp hd hτ hi hτi T⟩

private def edgeDiff (f : Support (positivePin p τ) → ℝ)
    (T : Support (positivePin p (insert i τ))) : ℝ :=
  f (includeEdge hp hτ hi hτi T) - f (omitEdge hp hd hτ hi hτi T)

private theorem edgeDiff_degree {j : ℕ} {f : Support (positivePin p τ) → ℝ}
    (hf : f ∈ polynomialSpace (positivePin p τ) (j+1)) :
    edgeDiff hp hd hτ hi hτi f ∈ polynomialSpace (positivePin p (insert i τ)) j := by
  classical
  unfold polynomialSpace at hf
  refine Submodule.span_induction
    (p := fun f _ => edgeDiff hp hd hτ hi hτi f ∈ polynomialSpace (positivePin p (insert i τ)) j)
    ?_ ?_ ?_ ?_ hf
  · rintro f ⟨A, hA, rfl⟩
    by_cases hAi : i ∈ A
    · have hcard : (A.erase i).card ≤ j := by
        have := Finset.card_erase_add_one hAi
        omega
      have heq : edgeDiff hp hd hτ hi hτi (fun S => if A ⊆ S.val then 1 else 0) =
          fun T => if A.erase i ⊆ T.val then 1 else 0 := by
        funext T
        have hiT := residual_notMem hp hτi T
        have hn : ¬ A ⊆ T.val := fun h => hiT (h hAi)
        have hiff : A ⊆ insert i T.val ↔ A.erase i ⊆ T.val := by
          simp only [Finset.subset_iff, mem_insert, mem_erase]
          grind
        simp [edgeDiff, includeEdge, omitEdge, hn, hiff]
      rw [heq]
      exact Submodule.subset_span ⟨A.erase i, hcard, rfl⟩
    · have heq : edgeDiff hp hd hτ hi hτi (fun S => if A ⊆ S.val then 1 else 0) = 0 := by
        funext T
        have hiff : A ⊆ insert i T.val ↔ A ⊆ T.val := by
          simp only [Finset.subset_iff, mem_insert]
          grind
        unfold edgeDiff
        change (if A ⊆ insert i T.val then (1 : ℝ) else 0) -
          (if A ⊆ T.val then 1 else 0) = 0
        by_cases h : A ⊆ T.val
        · rw [if_pos h, if_pos (hiff.mpr h), sub_self]
        · rw [if_neg h, if_neg (fun hA => h (hiff.mp hA)), sub_self]
      rw [heq]
      exact Submodule.zero_mem _
  · have heq : edgeDiff hp hd hτ hi hτi (0 : Support (positivePin p τ) → ℝ) = 0 := by
      ext; simp [edgeDiff]
    rw [heq]
    exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    have heq : edgeDiff hp hd hτ hi hτi (f + g) =
        edgeDiff hp hd hτ hi hτi f + edgeDiff hp hd hτ hi hτi g := by
      funext T
      simp only [edgeDiff, Pi.add_apply]
      ring
    rw [heq]
    exact Submodule.add_mem _ hf hg
  · intro r f _ hf
    have heq : edgeDiff hp hd hτ hi hτi (r • f) = r • edgeDiff hp hd hτ hi hτi f := by
      funext T
      simp only [edgeDiff, Pi.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.smul_mem _ _ hf

private theorem edge_normalization (T : Support (positivePin p (insert i τ))) :
    marginal (positivePin p τ) i * supportMass (positivePin p (insert i τ)) T =
      supportMass (positivePin p τ) (includeEdge hp hτ hi hτi T) := by
  have hdis := ((pin_pos_iff (pinMass_pos hp hτi)).1 T.property).1
  have hdis' := ((pin_pos_iff (pinMass_pos hp hτ)).1 (insertion_pos hp hτ hi hτi T)).1
  rw [pin_marginal p hi]
  change _ * positivePin p (insert i τ) T.val = positivePin p τ (insert i T.val)
  rw [positivePin, positivePin, if_pos hdis, if_pos hdis']
  rw [show τ ∪ insert i T.val = insert i τ ∪ T.val by grind]
  field_simp [(pinMass_pos hp hτi).ne', (pinMass_pos hp hτ).ne']

private theorem edge_ratio {κ : ℝ} (hratio : RatioBound p κ)
    (T : Support (positivePin p (insert i τ))) :
    supportMass (positivePin p τ) (includeEdge hp hτ hi hτi T) ≤
      κ * supportMass (positivePin p τ) (omitEdge hp hd hτ hi hτi T) := by
  obtain ⟨hdis, hpos⟩ := (pin_pos_iff (pinMass_pos hp hτ)).1 (omit_pos hp hd hτ hi hτi T)
  obtain ⟨hdis', hpos'⟩ := (pin_pos_iff (pinMass_pos hp hτ)).1 (insertion_pos hp hτ hi hτi T)
  have hiT := residual_notMem hp hτi T
  have h := hratio (τ ∪ T.val) i hpos (by simp [hi, hiT])
    (show 0 < p (insert i (τ ∪ T.val)) from (show τ ∪ insert i T.val = insert i (τ ∪ T.val) by grind) ▸ hpos')
  change positivePin p τ (insert i T.val) ≤ κ * positivePin p τ T.val
  rw [positivePin, positivePin, if_pos hdis, if_pos hdis']
  rw [show τ ∪ insert i T.val = insert i (τ ∪ T.val) by grind, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hpos).1 h) (pinMass_pos hp hτ).le

private theorem edge_pairs_sum (g : Support (positivePin p τ) → ℝ) (hg : ∀ S, 0 ≤ g S) :
    (∑ T, (g (includeEdge hp hτ hi hτi T) + g (omitEdge hp hd hτ hi hτi T))) ≤ ∑ S, g S := by
  classical
  let up := includeEdge hp hτ hi hτi
  let down := omitEdge hp hd hτ hi hτi
  have hup : Function.Injective up := by
    intro T U h
    have heq : insert i T.val = insert i U.val := congrArg Subtype.val h
    apply Subtype.ext
    have hT := residual_notMem hp hτi T
    have hU := residual_notMem hp hτi U
    have he := congrArg (fun S : Config N => S.erase i) heq
    simpa [hT, hU] using he
  have hdown : Function.Injective down := by
    intro T U h
    apply Subtype.ext
    exact congrArg (fun S : Support (positivePin p τ) => S.val) h
  have hdis : Disjoint (univ.image up) (univ.image down) := by
    rw [Finset.disjoint_left]
    intro S hS hT
    obtain ⟨T, _, rfl⟩ := mem_image.mp hS
    obtain ⟨U, _, he⟩ := mem_image.mp hT
    have heq : U.val = insert i T.val := congrArg Subtype.val he
    exact residual_notMem hp hτi U (heq.symm ▸ mem_insert_self _ _)
  change ∑ T, (g (up T) + g (down T)) ≤ _
  rw [Finset.sum_add_distrib, ← Finset.sum_image hup.injOn, ← Finset.sum_image hdown.injOn,
    ← Finset.sum_union hdis]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun S _ _ => hg S)

private theorem edge_norm {κ b : ℝ} (hk : 1 ≤ κ) (hb : 0 < b)
    (hratio : RatioBound p κ) (hlower : OccupiedLowerBound p b)
    (f : Support (positivePin p τ) → ℝ) :
    normTwo (supportMass (positivePin p (insert i τ))) (edgeDiff hp hd hτ hi hτi f) ≤
      Real.sqrt ((1+κ)/b) * normTwo (supportMass (positivePin p τ)) f := by
  let w := supportMass (positivePin p τ)
  let w' := supportMass (positivePin p (insert i τ))
  let df := edgeDiff hp hd hτ hi hτi f
  have hw : ∀ S, 0 < w S := fun S => S.property
  have hw' : ∀ T, 0 < w' T := fun T => T.property
  have ha := hlower τ i hτ hi hτi
  have hκ : 0 ≤ 1 + κ := by linarith
  have he : b * (normTwo w' df)^2 ≤ (1+κ) * (normTwo w f)^2 := by
    calc
      _ ≤ marginal (positivePin p τ) i * (normTwo w' df)^2 :=
        mul_le_mul_of_nonneg_right ha (sq_nonneg _)
      _ = ∑ T, w (includeEdge hp hτ hi hτi T) * (df T)^2 := by
        rw [normTwo_sq (fun T => (hw' T).le), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro T _
        rw [← mul_assoc]
        change (_ * supportMass _ T) * _ = _
        rw [edge_normalization hp hτ hi hτi T]
      _ ≤ ∑ T, (1+κ) * (w (includeEdge hp hτ hi hτi T) * (f (includeEdge hp hτ hi hτi T))^2 +
          w (omitEdge hp hd hτ hi hτi T) * (f (omitEdge hp hd hτ hi hτi T))^2) := by
        apply Finset.sum_le_sum
        intro T _
        exact paired_square (hw _) (hw _).le (edge_ratio hp hd hτ hi hτi hratio T)
      _ ≤ _ := by
        rw [← Finset.mul_sum, normTwo_sq (fun S => (hw S).le)]
        exact mul_le_mul_of_nonneg_left (edge_pairs_sum hp hd hτ hi hτi
          (fun S => w S * (f S)^2) (fun S => mul_nonneg (hw S).le (sq_nonneg _))) hκ
  have hsquare : (normTwo w' df)^2 ≤ (Real.sqrt ((1+κ)/b) * normTwo w f)^2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hκ hb.le)]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hb).2 (by simpa [mul_comm ((normTwo w' df)^2) b] using he)
  have hright : 0 ≤ Real.sqrt ((1+κ)/b) * normTwo w f :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  exact le_of_sq_le_sq hsquare hright

end Edges
end MatchingNearLinear.Glauber

open MatchingNearLinear.Glauber

set_option maxHeartbeats 400000 in
open Classical in
theorem solution
    (N : ℕ) (_hN : 1 ≤ N) (p : Config N → ℝ) (hp : IsSubsetLaw p)
    (hd : DownwardClosed p) (_hnt : 2 ≤ Fintype.card (Support p))
    (κ b : ℝ) (hk : 1 ≤ κ) (hb : 0 < b ∧ b ≤ 1)
    (hratio : RatioBound p κ) (hlower : OccupiedLowerBound p b)
    (τ : Config N) (hτ : 0 < p τ) (j : ℕ)
    (f : Support (positivePin p τ) → ℝ) (hf : f ∈ polynomialSpace (positivePin p τ) j) :
    normInfinity f ≤ (1+(N:ℝ)*Real.sqrt ((1+κ)/b))^j *
      normTwo (supportMass (positivePin p τ)) f := by
  generalize hdC : Real.sqrt ((1 + κ) / b) = C
  have hC : 0 ≤ C := hdC ▸ Real.sqrt_nonneg _
  let B := 1 + (N : ℝ) * C
  have hB : 1 ≤ B := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hC)
  change normInfinity f ≤ B^j * _
  induction j generalizing τ with
  | zero =>
    let ν := positivePin p τ
    have hempty : 0 < ν ∅ := (pin_pos_iff (pinMass_pos hp hτ)).2 (by simpa using hτ)
    let : Nonempty (Support ν) := ⟨⟨∅, hempty⟩⟩
    obtain ⟨A, hA⟩ := anchor (fun S : Support ν => S.property)
      (sum_supportMass (pin_probability hp hτ)) f
    unfold normInfinity
    refine csSup_le ⟨|f A|, ?_⟩ ?_
    · exact ⟨A, rfl⟩
    rintro _ ⟨S, rfl⟩
    change |f S| ≤ B^0 * _
    rw [polynomial_constant hf S A, pow_zero, one_mul]
    exact hA
  | succ j ih =>
    let ν := positivePin p τ
    have hempty : 0 < ν ∅ := (pin_pos_iff (pinMass_pos hp hτ)).2 (by simpa using hτ)
    let : Nonempty (Support ν) := ⟨⟨∅, hempty⟩⟩
    obtain ⟨A, hA⟩ := anchor (fun S : Support ν => S.property)
      (sum_supportMass (pin_probability hp hτ)) f
    let L := normTwo (supportMass ν) f
    let c := B^j * (C * L)
    have hL : 0 ≤ L := Real.sqrt_nonneg _
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hstep : ∀ S i (hS : 0 < ν S) (hI : 0 < ν (insert i S)),
        i ∉ S → |f ⟨insert i S, hI⟩ - f ⟨S, hS⟩| ≤ c := by
      intro S i hS hI hiS
      obtain ⟨hdis, hpos⟩ := (pin_pos_iff (pinMass_pos hp hτ)).1 hI
      have hiτ : i ∉ τ := fun h => Finset.disjoint_left.mp hdis h (mem_insert_self _ _)
      have hτi : 0 < p (insert i τ) := hd _ _ hpos (by grind)
      let T : Support (positivePin p (insert i τ)) := ⟨S, residual_pos hp hτ hτi hiS hI⟩
      let g := edgeDiff hp hd hτ hiτ hτi f
      change |g T| ≤ c
      have hg : g ∈ polynomialSpace (positivePin p (insert i τ)) j :=
        edgeDiff_degree hp hd hτ hiτ hτi hf
      have hnorm := edge_norm hp hd hτ hiτ hτi hk hb.1 hratio hlower f
      rw [hdC] at hnorm
      exact (normInfinity_apply g T).trans ((ih (insert i τ) hτi g hg).trans
        (mul_le_mul_of_nonneg_left hnorm (pow_nonneg (by linarith) _)))
    unfold normInfinity
    refine csSup_le ⟨|f A|, ?_⟩ ?_
    · exact ⟨A, rfl⟩
    rintro _ ⟨S, rfl⟩
    have hvar := variation (fun S => 0 < ν S) (fun h hs => pin_downward hp hd hτ _ _ h hs)
      (fun S hS => f ⟨S, hS⟩) c hc hstep S.val A.val S.property A.property
    rw [Fintype.card_fin] at hvar
    calc
      |f S| ≤ |f S - f A| + |f A| := by
        simpa only [sub_add_cancel] using abs_add_le (f S - f A) (f A)
      _ ≤ (N:ℝ) * c + L := add_le_add hvar hA
      _ ≤ (N:ℝ) * c + B^j * L := by
        have hpow : 1 ≤ B^j := one_le_pow₀ hB
        nlinarith only [mul_le_mul_of_nonneg_right hpow hL]
      _ = B^(j+1) * L := by unfold c B; rw [pow_succ]; ring
