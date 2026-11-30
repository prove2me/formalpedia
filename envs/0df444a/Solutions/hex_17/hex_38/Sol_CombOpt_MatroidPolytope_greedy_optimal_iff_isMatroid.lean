-- Prove2me | solution 1 for CombOpt.MatroidPolytope.greedy_optimal_iff_isMatroid
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:09:06.526157+00:00
-- url     : https://prove2.me/submissions/f69b5627-f42a-40d7-8712-476c488337b4

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_43.hex_7b.Def_CombOpt_MatroidPolytope_IsMaxWeightIndep
import Definitions.hex_20.hex_04.Def_CombOpt_MatroidPolytope_IsGreedyOutput

/-!
Informal proof. Three implications: matroid ⇒ (every run optimal) ⇒ (some run optimal) ⇒ matroid.

1. Matroid ⇒ every greedy output is optimal: Theorem 8.2, copied from the accepted proof
   (`gm_greedy_maxWeight`): the greedy invariant gives the local conditions of Cor. 8.6, whose
   sufficiency half is proved by an exchange argument in the Mathlib matroid that (M0)–(M2) define.
2. Every run optimal ⇒ some run optimal: a run exists. From any `J`, if some admissible `e`
   exists, take one of maximum `c e` (a greedy step; `|J|` grows, bounded by `|α|`), else stop.
3. Some run optimal ⇒ matroid. Suppose (M2) fails: bases `J₁`, `J₂` of `A` with `|J₁| < |J₂|`.
   Put `c = 1 + ε` on `J₁`, `1` on `J₂ \ J₁`, `0` elsewhere, `ε = 1/(|J₁| + 1)`. Every reachable
   `T` stays inside `J₁`: a step adding `g ∉ J₁` is impossible, because an unused `e ∈ J₁ \ T` would
   beat `g` (`c e > c g`), and if `T = J₁` then `J₁ + g ⊆ A` is independent, against maximality of
   `J₁` in `A`. A stopped run inside `J₁` equals `J₁` (every `e ∈ J₁` is admissible). But
   `c(J₁) = |J₁|(1 + ε) < |J₁| + 1 ≤ |J₂| ≤ c(J₂)`, so the output `J₁` is not optimal.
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

theorem gm_greedy_maxWeight {α : Type u_1} [Fintype α] [DecidableEq α] (I : Finset α → Prop)
    (hI : CombOpt.MatroidPolytope.IsMatroid I) (c : α → ℝ) (J : Finset α)
    (hJ : CombOpt.MatroidPolytope.IsGreedyOutput I c J) :
    CombOpt.MatroidPolytope.IsMaxWeightIndep I c J := by
  obtain ⟨hreach, hstop⟩ := hJ
  obtain ⟨hJI, hpos, hexch⟩ := greedy_invariant I hI c J hreach
  refine ⟨hJI, fun K hK => mw_le_of_local I hI c J hJI (fun e he => (hpos e he).le)
    (fun e he hins => ?_) hexch _ K hK rfl⟩
  by_contra h
  exact hstop ⟨e, he, lt_of_not_ge h, hins⟩


theorem gm_exists_run {α : Type u_1} [Fintype α] [DecidableEq α] (I : Finset α → Prop)
    (c : α → ℝ) : ∀ n, ∀ J : Finset α, Fintype.card α - J.card = n →
      ∃ J', Relation.ReflTransGen (GreedyStep I c) J J' ∧
        ¬ ∃ e : α, e ∉ J' ∧ 0 < c e ∧ I (insert e J') := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro J hn
  by_cases h : ∃ e : α, e ∉ J ∧ 0 < c e ∧ I (insert e J)
  · obtain ⟨g, hgS, hgmax⟩ := Finset.exists_max_image
      (Finset.univ.filter (fun e => e ∉ J ∧ 0 < c e ∧ I (insert e J))) c
      (by obtain ⟨e, he⟩ := h; exact ⟨e, by simpa using he⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgS hgmax
    have hstep : GreedyStep I c J (insert g J) :=
      ⟨g, hgS.1, hgS.2.1, hgS.2.2, fun f hf hcf hfI => hgmax f ⟨hf, hcf, hfI⟩, rfl⟩
    have hcard : (insert g J).card = J.card + 1 := Finset.card_insert_of_notMem hgS.1
    have hle : (insert g J).card ≤ Fintype.card α := Finset.card_le_univ _
    obtain ⟨J', hr, hs⟩ := ih (Fintype.card α - (insert g J).card) (by omega) (insert g J) rfl
    exact ⟨J', Relation.ReflTransGen.head hstep hr, hs⟩
  · exact ⟨J, Relation.ReflTransGen.refl, h⟩

theorem gm_run_sub {α : Type u_1} [DecidableEq α] (I : Finset α → Prop)
    (hI : SubsamplingSM.Offline.IsIndepSystem I) (c : α → ℝ) (A J₁ : Finset α)
    (h₁ : IsBasisOf I A J₁) (hpA : ∀ x, 0 < c x → x ∈ A) (hgt : ∀ x ∈ J₁, ∀ y, y ∉ J₁ → c y < c x)
    (T : Finset α) (hT : Relation.ReflTransGen (GreedyStep I c) ∅ T) : T ⊆ J₁ := by
  induction hT with
  | refl => exact Finset.empty_subset _
  | @tail T T' _ hstep ih =>
    obtain ⟨g, hgT, hg, hgI, hgmax, rfl⟩ := hstep
    refine Finset.insert_subset ?_ ih
    by_contra hgJ
    by_cases hrest : ∃ e ∈ J₁, e ∉ T
    · obtain ⟨e, heJ, heT⟩ := hrest
      have h1 := hgt e heJ g hgJ
      have h2 := hgmax e heT (by linarith) (hI.2 _ _ (Finset.insert_subset heJ ih) h₁.2.1)
      linarith
    · push Not at hrest
      have hTJ : T = J₁ := Finset.Subset.antisymm ih hrest
      subst hTJ
      have := h₁.2.2 (insert g T) (Finset.subset_insert _ _)
        (Finset.insert_subset (hpA g hg) h₁.1) hgI
      exact hgJ (this ▸ Finset.mem_insert_self g T)

theorem gm_not_matroid {α : Type u_1} [DecidableEq α] (I : Finset α → Prop)
    (hI : SubsamplingSM.Offline.IsIndepSystem I)
    (hex : ∀ c : α → ℝ, ∃ J : Finset α, IsGreedyOutput I c J ∧ IsMaxWeightIndep I c J)
    (A J₁ J₂ : Finset α) (h₁ : IsBasisOf I A J₁) (h₂ : IsBasisOf I A J₂)
    (hlt : J₁.card < J₂.card) : False := by
  set ε : ℝ := 1 / ((J₁.card : ℝ) + 1) with hε
  have hεpos : 0 < ε := by positivity
  set c : α → ℝ := fun x => if x ∈ J₁ then 1 + ε else if x ∈ J₂ then 1 else 0 with hc
  obtain ⟨T, ⟨hr, hs⟩, hmw⟩ := hex c
  have hpA : ∀ x, 0 < c x → x ∈ A := by
    intro x hx
    simp only [hc] at hx
    split_ifs at hx with h1 h2
    · exact h₁.1 h1
    · exact h₂.1 h2
    · exact absurd hx (lt_irrefl 0)
  have hgt : ∀ x ∈ J₁, ∀ y, y ∉ J₁ → c y < c x := by
    intro x hx y hy
    simp only [hc, if_pos hx, if_neg hy]
    split_ifs <;> linarith
  have hsub := gm_run_sub I hI c A J₁ h₁ hpA hgt T hr
  have hTJ : T = J₁ := by
    refine Finset.Subset.antisymm hsub (fun e he => ?_)
    by_contra heT
    exact hs ⟨e, heT, by simp only [hc, if_pos he]; linarith,
      hI.2 _ _ (Finset.insert_subset he hsub) h₁.2.1⟩
  subst hTJ
  have hle := hmw.2 J₂ h₂.2.1
  have w1 : weight c T = T.card * (1 + ε) := by
    unfold weight
    rw [Finset.sum_congr rfl (fun x hx => if_pos hx)]
    simp
    ring
  have w2 : (J₂.card : ℝ) ≤ weight c J₂ := by
    have := Finset.card_nsmul_le_sum J₂ c 1 (fun x hx => by
      simp only [hc]
      split_ifs
      · linarith
      · exact le_rfl)
    simpa [weight] using this
  have hcast : (T.card : ℝ) + 1 ≤ J₂.card := by exact_mod_cast hlt
  have hfrac : (T.card : ℝ) * ε < 1 := by
    rw [hε, mul_one_div, div_lt_one (by positivity)]
    linarith
  nlinarith

theorem solution {α : Type u_1} [Fintype α] [DecidableEq α] (I : Finset α → Prop)
    (hI : SubsamplingSM.Offline.IsIndepSystem I) :
    (CombOpt.MatroidPolytope.IsMatroid I ↔
        ∀ (c : α → ℝ) (J : Finset α), CombOpt.MatroidPolytope.IsGreedyOutput I c J →
          CombOpt.MatroidPolytope.IsMaxWeightIndep I c J) ∧
      (CombOpt.MatroidPolytope.IsMatroid I ↔
        ∀ c : α → ℝ, ∃ J : Finset α, CombOpt.MatroidPolytope.IsGreedyOutput I c J ∧
          CombOpt.MatroidPolytope.IsMaxWeightIndep I c J) := by
  have hA : IsMatroid I → ∀ (c : α → ℝ) (J : Finset α), IsGreedyOutput I c J →
      IsMaxWeightIndep I c J := fun hM c J hJ => gm_greedy_maxWeight I hM c J hJ
  have hB : (∀ (c : α → ℝ) (J : Finset α), IsGreedyOutput I c J → IsMaxWeightIndep I c J) →
      ∀ c : α → ℝ, ∃ J : Finset α, IsGreedyOutput I c J ∧ IsMaxWeightIndep I c J := by
    intro h c
    obtain ⟨J, hr, hs⟩ := gm_exists_run I c _ ∅ rfl
    exact ⟨J, ⟨hr, hs⟩, h c J ⟨hr, hs⟩⟩
  have hC : (∀ c : α → ℝ, ∃ J : Finset α, IsGreedyOutput I c J ∧ IsMaxWeightIndep I c J) →
      IsMatroid I := by
    intro hex
    refine ⟨hI, fun A J₁ J₂ h₁ h₂ => ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact gm_not_matroid I hI hex A J₁ J₂ h₁ h₂ hlt
    · exact gm_not_matroid I hI hex A J₂ J₁ h₂ h₁ hlt
  exact ⟨⟨hA, fun h => hC (hB h)⟩, ⟨fun hM => hB (hA hM), hC⟩⟩

end
