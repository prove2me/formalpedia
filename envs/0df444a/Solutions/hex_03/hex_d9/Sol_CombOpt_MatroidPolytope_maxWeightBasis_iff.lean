-- Prove2me | solution 1 for CombOpt.MatroidPolytope.maxWeightBasis_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:06:32.471152+00:00
-- url     : https://prove2.me/submissions/89784aa2-9c09-4ea3-bfd6-e27c87117944

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_55.hex_a7.Def_CombOpt_MatroidPolytope_weight

/-!
Informal proof.

By (M2), all bases of `univ` have the size of `J`, and an independent set of that size is a basis
(extend it to a basis of `univ`; the extension has the same size, so nothing was added).

(→) If `e ∉ J`, `f ∈ J` and `J' = J + e - f` is independent, then `|J'| = |J|`, so `J'` is a
basis and `c(J) + c e - c f = c(J') ≤ c(J)`.

(←) Shift the weights: `c' = c + K` with `K = Σ |c x|`, so `c' ≥ 0`. For `c'`, condition (a) of
Cor. 8.6 holds because `c' ≥ 0`, (b) is vacuous because `J` is a maximal independent set, and
(c) is the exchange condition (the shift cancels). The (←) half of Cor. 8.6 (`mw_le_of_local`,
copied from the accepted proof) gives `c'(J') ≤ c'(J)` for every independent `J'`. For a basis
`J'`, `|J'| = |J|`, so `c'(J') - c'(J) = c(J') - c(J)`.
-/

open CombOpt.MatroidPolytope

section
universe u_1

theorem mw_exists_basis_superset {α : Type u_1} [DecidableEq α] (I : Finset α → Prop)
    {X A : Finset α} (hX : I X) (hXA : X ⊆ A) : ∃ B, X ⊆ B ∧ IsBasisOf I A B := by
  classical
  obtain ⟨K, hK, hmax⟩ := Finset.exists_max_image
    (A.powerset.filter (fun K => X ⊆ K ∧ I K)) Finset.card ⟨X, by simp [hXA, hX]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hK hmax
  refine ⟨K, hK.2.1, hK.1, hK.2.2, fun J hKJ hJA hJ => ?_⟩
  exact (Finset.eq_of_subset_of_card_le hKJ (hmax J ⟨hJA, hK.2.1.trans hKJ, hJ⟩)).symm

theorem mw_aug {α : Type u_1} [DecidableEq α] (I : Finset α → Prop) (hI : IsMatroid I)
    ⦃X Y : Finset α⦄ (hX : I X) (hY : I Y) (hlt : X.card < Y.card) :
    ∃ e ∈ Y, e ∉ X ∧ I (insert e X) := by
  obtain ⟨⟨-, hsub⟩, hax⟩ := hI
  obtain ⟨B, hXB, hB⟩ := mw_exists_basis_superset I hX (Finset.subset_union_left (s₂ := Y))
  obtain ⟨B', hYB', hB'⟩ := mw_exists_basis_superset I hY (Finset.subset_union_right (s₁ := X))
  have hcard := hax _ _ _ hB hB'
  have hne : B ≠ X := by
    rintro rfl
    have := Finset.card_le_card hYB'
    omega
  obtain ⟨e, heB, heX⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hXB, hne.symm⟩)
  have heY : e ∈ Y := by
    rcases Finset.mem_union.1 (hB.1 heB) with h | h
    · exact absurd h heX
    · exact h
  exact ⟨e, heY, heX, hsub _ _ (Finset.insert_subset heB hXB) hB.2.1⟩

/-- The platform matroid as a Mathlib matroid on `univ`. -/
noncomputable def mwMatroid {α : Type u_1} [DecidableEq α] (I : Finset α → Prop)
    (hI : IsMatroid I) : _root_.Matroid α :=
  (IndepMatroid.ofFinset Set.univ I hI.1.1 (fun _ _ hJ hIJ => hI.1.2 _ _ hIJ hJ) (mw_aug I hI)
    (fun _ _ => Set.subset_univ _)).matroid

theorem mw_indep {α : Type u_1} [DecidableEq α] (I : Finset α → Prop) (hI : IsMatroid I)
    (K : Finset α) : (mwMatroid I hI).Indep (K : Set α) ↔ I K := by
  simp [mwMatroid]

theorem mw_le_of_local {α : Type u_1} [DecidableEq α] (I : Finset α → Prop) (hI : IsMatroid I)
    (c : α → ℝ) (J : Finset α) (hJ : I J) (ha : ∀ e ∈ J, 0 ≤ c e)
    (hb : ∀ e, e ∉ J → I (insert e J) → c e ≤ 0)
    (hc : ∀ e f, e ∉ J → f ∈ J → I ((insert e J).erase f) → c e ≤ c f) :
    ∀ n, ∀ K : Finset α, I K → (K \ J).card = n → weight c K ≤ weight c J := by
  set N := mwMatroid I hI
  have hE : N.E = Set.univ := rfl
  have hJN : N.Indep (J : Set α) := (mw_indep I hI J).2 hJ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hK hn
  rcases (K \ J).eq_empty_or_nonempty with h | ⟨e, he⟩
  · have hKJ : K ⊆ J := Finset.sdiff_eq_empty_iff_subset.1 h
    exact Finset.sum_le_sum_of_subset_of_nonneg hKJ (fun i hi _ => ha i hi)
  obtain ⟨heK, heJ⟩ := Finset.mem_sdiff.1 he
  set K₀ := K.erase e
  have hK₀ : I K₀ := hI.1.2 _ _ (Finset.erase_subset _ _) hK
  have hK₀w : weight c K₀ + c e = weight c K := Finset.sum_erase_add _ _ heK
  have hK₀n : (K₀ \ J).card < n := by
    rw [← hn, Finset.erase_sdiff_comm, Finset.card_erase_of_mem he]
    exact Nat.sub_lt (Finset.card_pos.2 ⟨e, he⟩) one_pos
  by_cases hins : I (insert e J)
  · have := hb e heJ hins
    have := ih _ hK₀n K₀ hK₀ rfl
    unfold weight at *
    linarith
  have heJ' : e ∉ (J : Set α) := by simpa using heJ
  have hecl : e ∈ N.closure (J : Set α) := by
    by_contra hcl
    apply hins
    rw [← mw_indep I hI, Finset.coe_insert, hJN.insert_indep_iff_of_notMem heJ']
    exact ⟨Set.mem_univ _, hcl⟩
  set C := N.fundCircuit e (J : Set α)
  have hC : N.IsCircuit C := hJN.fundCircuit_isCircuit hecl heJ'
  have hK₀N : N.Indep (K₀ : Set α) := (mw_indep I hI K₀).2 hK₀
  have heK₀ : e ∉ (K₀ : Set α) := by simp [K₀]
  obtain ⟨f, hfC, hfcl⟩ : ∃ f ∈ C \ {e}, f ∉ N.closure (K₀ : Set α) := by
    by_contra hall
    push Not at hall
    have hsub : N.closure (C \ {e}) ⊆ N.closure (K₀ : Set α) :=
      N.closure_subset_closure_of_subset_closure hall
    have hecl' := hsub (hC.mem_closure_sdiff_singleton_of_mem (N.mem_fundCircuit e _))
    have hKN : N.Indep (K : Set α) := (mw_indep I hI K).2 hK
    rw [← Finset.insert_erase heK, Finset.coe_insert, hK₀N.insert_indep_iff_of_notMem heK₀]
      at hKN
    exact hKN.2 hecl'
  obtain ⟨hfC, hfe⟩ := hfC
  have hfe : f ≠ e := hfe
  have hfJ : f ∈ J := by
    have := N.fundCircuit_subset_insert e (J : Set α) hfC
    rcases this with h | h
    · exact absurd h hfe
    · exact_mod_cast h
  have hfK₀ : f ∉ K₀ := by
    intro h
    exact hfcl (N.subset_closure (K₀ : Set α) (by simp [hE]) (by exact_mod_cast h))
  have hK' : I (insert f K₀) := by
    rw [← mw_indep I hI, Finset.coe_insert, hK₀N.insert_indep_iff_of_notMem (by exact_mod_cast hfK₀)]
    exact ⟨Set.mem_univ _, hfcl⟩
  have hexch : I ((insert e J).erase f) := by
    rw [← mw_indep I hI, Finset.coe_erase, Finset.coe_insert]
    exact (hJN.mem_fundCircuit_iff hecl heJ').1 hfC
  have hcef := hc e f heJ hfJ hexch
  have hK'w : weight c (insert f K₀) = c f + weight c K₀ := Finset.sum_insert hfK₀
  have hK'n : (insert f K₀ \ J).card < n := by
    rw [Finset.insert_sdiff_of_mem _ hfJ]
    exact hK₀n
  have := ih _ hK'n (insert f K₀) hK' rfl
  linarith

theorem mwb_basis_of_card {α : Type u_1} [Fintype α] [DecidableEq α] (I : Finset α → Prop)
    (hI : IsMatroid I) {J K : Finset α} (hJ : IsBasisOf I Finset.univ J) (hK : I K)
    (hcard : K.card = J.card) : IsBasisOf I Finset.univ K := by
  refine ⟨Finset.subset_univ _, hK, fun K' hKK' _ hK' => ?_⟩
  obtain ⟨B, hK'B, hB⟩ := mw_exists_basis_superset I hK' (Finset.subset_univ K')
  have hBJ := hI.2 _ _ _ hB hJ
  have hle : B.card ≤ K.card := by omega
  have hKB := Finset.eq_of_subset_of_card_le (hKK'.trans hK'B) hle
  subst hKB
  exact Finset.Subset.antisymm hK'B hKK'

theorem mwb_weight_shift {α : Type u_1} (c : α → ℝ) (k : ℝ) (X : Finset α) :
    weight (fun x => c x + k) X = weight c X + k * X.card := by
  unfold weight
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem solution {α : Type u_1} [Fintype α] [DecidableEq α] (I : Finset α → Prop)
    (hI : CombOpt.MatroidPolytope.IsMatroid I) (c : α → ℝ) (J : Finset α)
    (hJ : CombOpt.MatroidPolytope.IsBasisOf I Finset.univ J) :
    (∀ J' : Finset α, CombOpt.MatroidPolytope.IsBasisOf I Finset.univ J' →
        CombOpt.MatroidPolytope.weight c J' ≤ CombOpt.MatroidPolytope.weight c J) ↔
      ∀ e f, e ∉ J → f ∈ J → I ((insert e J).erase f) → c e ≤ c f := by
  constructor
  · intro hopt e f he hf hins
    have hfi : f ∈ insert e J := Finset.mem_insert_of_mem hf
    have hcard : ((insert e J).erase f).card = J.card := by
      rw [Finset.card_erase_of_mem hfi, Finset.card_insert_of_notMem he]
      simp
    have h1 := hopt _ (mwb_basis_of_card I hI hJ hins hcard)
    have h2 : weight c ((insert e J).erase f) + c f = weight c (insert e J) :=
      Finset.sum_erase_add _ _ hfi
    have h3 : weight c (insert e J) = c e + weight c J := Finset.sum_insert he
    linarith
  · intro hex J' hJ'
    set k : ℝ := ∑ x, |c x|
    have hk : ∀ x, 0 ≤ c x + k := by
      intro x
      have h1 : |c x| ≤ k :=
        Finset.single_le_sum (f := fun x => |c x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
      have h2 := neg_abs_le (c x)
      linarith
    have hmain := mw_le_of_local I hI (fun x => c x + k) J hJ.2.1 (fun e _ => hk e)
      (fun e he hins => absurd (hJ.2.2 _ (Finset.subset_insert e J) (Finset.subset_univ _) hins
        ▸ Finset.mem_insert_self e J) he)
      (fun e f he hf hins => by have := hex e f he hf hins; linarith) _ J' hJ'.2.1 rfl
    rw [mwb_weight_shift, mwb_weight_shift, hI.2 _ _ _ hJ' hJ] at hmain
    linarith

end
