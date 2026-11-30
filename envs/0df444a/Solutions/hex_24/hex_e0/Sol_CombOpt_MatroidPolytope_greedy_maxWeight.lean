-- Prove2me | solution 1 for CombOpt.MatroidPolytope.greedy_maxWeight
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:36:39.997134+00:00
-- url     : https://prove2.me/submissions/a71af4aa-efc8-4a14-8cf5-65246c9f6443

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_43.hex_7b.Def_CombOpt_MatroidPolytope_IsMaxWeightIndep
import Definitions.hex_20.hex_04.Def_CombOpt_MatroidPolytope_IsGreedyOutput

/-!
Informal proof.

Every set reachable from `∅` by greedy steps satisfies: (i) it is independent, (ii) all its elements
have `c > 0`, (iii) if `e ∉ J`, `f ∈ J` and `J + e - f` is independent, then `c e ≤ c f`.
Induction along the steps `J → J + g`, where `g ∉ J`, `c g > 0`, `J + g` is independent and `c g`
is maximal among such elements. For (iii) at `J + g`: if `f = g`, then `J + g + e - g = J + e` is
independent, so `c e ≤ c g` by maximality when `c e > 0`, and `c e ≤ 0 < c g` otherwise. If
`f ≠ g`, then `J + e - f ⊆ J + g + e - f` is independent by (M1), and (iii) for `J` applies.
At an output the loop condition fails, so `J + e` independent and `e ∉ J` give `c e ≤ 0`.
These are conditions (a)–(c) of the local optimality criterion (Cook et al., Cor. 8.6), whose
sufficiency direction is proved below by an exchange argument in the Mathlib matroid that (M0)–(M2)
define: for independent `K`, induct on `|K \ J|`; take `e ∈ K \ J`; either `J + e` is independent
(so `c e ≤ 0` and drop `e`), or swap `e` for an `f` of its fundamental circuit in `J` lying outside
the closure of `K - e` (so `c e ≤ c f`).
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

theorem greedy_invariant {α : Type u_1} [DecidableEq α] (I : Finset α → Prop) (hI : IsMatroid I)
    (c : α → ℝ) (T : Finset α) (hT : Relation.ReflTransGen (GreedyStep I c) ∅ T) :
    I T ∧ (∀ x ∈ T, 0 < c x) ∧
      (∀ e f, e ∉ T → f ∈ T → I ((insert e T).erase f) → c e ≤ c f) := by
  induction hT with
  | refl => exact ⟨hI.1.1, by simp, by simp⟩
  | @tail J J' _ hstep ih =>
    obtain ⟨hJI, hpos, hexch⟩ := ih
    obtain ⟨g, hgJ, hg, hgI, hgmax, rfl⟩ := hstep
    refine ⟨hgI, fun x hx => ?_, fun e f he hf hins => ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hg
      · exact hpos x hx
    have heg : e ≠ g := fun h => he (h ▸ Finset.mem_insert_self _ _)
    have heJ : e ∉ J := fun h => he (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hf with rfl | hfJ
    · have hsub : insert e J ⊆ (insert e (insert f J)).erase f := by
        intro x hx
        rw [Finset.mem_erase]
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact ⟨heg, Finset.mem_insert_self _ _⟩
        · exact ⟨fun h => hgJ (h ▸ hx), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)⟩
      have hins' : I (insert e J) := hI.1.2 _ _ hsub hins
      by_cases hce : 0 < c e
      · exact hgmax e heJ hce hins'
      · linarith
    · have hsub : (insert e J).erase f ⊆ (insert e (insert g J)).erase f := by
        intro x hx
        rw [Finset.mem_erase] at hx ⊢
        refine ⟨hx.1, ?_⟩
        rcases Finset.mem_insert.1 hx.2 with rfl | hx2
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx2)
      exact hexch e f heJ hfJ (hI.1.2 _ _ hsub hins)

theorem solution {α : Type u_1} [Fintype α] [DecidableEq α] (I : Finset α → Prop)
    (hI : CombOpt.MatroidPolytope.IsMatroid I) (c : α → ℝ) (J : Finset α)
    (hJ : CombOpt.MatroidPolytope.IsGreedyOutput I c J) :
    CombOpt.MatroidPolytope.IsMaxWeightIndep I c J := by
  obtain ⟨hreach, hstop⟩ := hJ
  obtain ⟨hJI, hpos, hexch⟩ := greedy_invariant I hI c J hreach
  refine ⟨hJI, fun K hK => mw_le_of_local I hI c J hJI (fun e he => (hpos e he).le)
    (fun e he hins => ?_) hexch _ K hK rfl⟩
  by_contra h
  exact hstop ⟨e, he, lt_of_not_ge h, hins⟩

end
