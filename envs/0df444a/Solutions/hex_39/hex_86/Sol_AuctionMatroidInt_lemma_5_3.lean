-- Prove2me | solution 1 for AuctionMatroidInt.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:38:09.237265+00:00
-- url     : https://prove2.me/submissions/7cd10b23-9836-4f88-91db-ff0eeebd84bb

import Mathlib
import Definitions.hex_55.hex_5d.Def_CombOpt_MatroidPolytope_IsMatroid
import Definitions.hex_ba.hex_dc.Def_AuctionMatroidInt_QueryTree
import Definitions.hex_38.hex_0b.Def_AuctionMatroidInt_IsMaxBase
import Definitions.hex_29.hex_a8.Def_AuctionMatroidInt_maxBaseWeight
import Definitions.hex_62.hex_98.Def_AuctionMatroidInt_roundUp
import Definitions.hex_55.hex_a7.Def_CombOpt_MatroidPolytope_weight
import Definitions.hex_ae.hex_23.Def_AuctionMatroidInt_Loopless
import Definitions.hex_6b.hex_0e.Def_AuctionMatroidInt_Alg3RoundStart
import Definitions.hex_1f.hex_6b.Def_AuctionMatroidInt_potential
import Definitions.hex_43.hex_7b.Def_CombOpt_MatroidPolytope_IsMaxWeightIndep

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Basic

open CombOpt.MatroidPolytope

variable {α : Type*} [DecidableEq α]

/-- Any independent subset of `A` extends to a basis of `A`. -/
lemma exists_basis_extend [Fintype α] (I : Finset α → Prop) (A J : Finset α) (hJ : I J)
    (hJA : J ⊆ A) : ∃ B, IsBasisOf I A B ∧ J ⊆ B := by
  classical
  let C : Finset (Finset α) := A.powerset.filter (fun J' => J ⊆ J' ∧ I J')
  have hne : C.Nonempty := ⟨J, by simp [C, hJA, hJ]⟩
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image C Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hB
  refine ⟨B, ⟨hB.1, hB.2.2, ?_⟩, hB.2.1⟩
  intro J' hBJ' hJ'A hJ'
  have : J' ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hJ'A, hB.2.1.trans hBJ', hJ'⟩
  have := hmax J' this
  exact (Finset.eq_of_subset_of_card_le hBJ' this).symm

end AuctionMatroidInt.Dev.Basic
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Conv

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma aug (I : Finset α → Prop) (hI : IsMatroid I) (A B : Finset α) (hA : I A) (hB : I B)
    (h : A.card < B.card) : ∃ e ∈ B, e ∉ A ∧ I (insert e A) := by
  obtain ⟨BA, hBA, hABA⟩ := exists_basis_extend I (A ∪ B) A hA Finset.subset_union_left
  obtain ⟨BB, hBB, hBBB⟩ := exists_basis_extend I (A ∪ B) B hB Finset.subset_union_right
  have hc := hI.2 _ _ _ hBA hBB
  have hlt : A.card < BA.card := by
    have := Finset.card_le_card hBBB
    omega
  obtain ⟨e, heBA, heA⟩ : ∃ e ∈ BA, e ∉ A := by
    by_contra hcon
    push_neg at hcon
    have := Finset.card_le_card (show BA ⊆ A from hcon)
    omega
  have heAB := hBA.1 heBA
  rcases Finset.mem_union.mp heAB with h1 | h1
  · exact absurd h1 heA
  · exact ⟨e, h1, heA, hI.1.2 _ _ (Finset.insert_subset heBA hABA) hBA.2.1⟩

/-- The matroid on `α` with independent sets `I`. -/
noncomputable def toIM (I : Finset α → Prop) (hI : IsMatroid I) : IndepMatroid α :=
  IndepMatroid.ofFinset (Set.univ : Set α) I hI.1.1
    (fun A B hB hAB => hI.1.2 A B hAB hB) (fun A B hA hB h => aug I hI A B hA hB h)
    (fun _ _ => Set.subset_univ _)

noncomputable def toM (I : Finset α → Prop) (hI : IsMatroid I) : Matroid α := (toIM I hI).matroid

lemma toM_indep (I : Finset α → Prop) (hI : IsMatroid I) (F : Finset α) :
    (toM I hI).Indep (F : Set α) ↔ I F := by
  have h := IndepMatroid.ofFinset_indep (Set.univ : Set α) I hI.1.1
    (fun A B hB hAB => hI.1.2 A B hAB hB) (fun A B hA hB h => aug I hI A B hA hB h)
    (fun _ _ => Set.subset_univ _) (I := F)
  exact h

lemma toM_E (I : Finset α → Prop) (hI : IsMatroid I) : (toM I hI).E = Set.univ := rfl

end AuctionMatroidInt.Dev.Conv
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L51

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

end AuctionMatroidInt.Dev.L51

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Alg3

open CombOpt.MatroidPolytope AuctionMatroidInt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The price/set invariant of Observation 5.2 (a). -/
def Inv (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) : Prop :=
  I₂ X ∧ ∀ e ∈ X, ε * w e ≤ π e ∧ π e < w e

lemma roundUp_pos_iff (ε u : ℝ) (hε : 0 < ε) : 0 < roundUp ε u ↔ 0 < u := by
  unfold roundUp
  split_ifs with h
  · simp only [h, iff_true]; exact zpow_pos (by linarith) _
  · simp [h]

lemma pbar_swap (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : ¬ I₂ (insert e X)) (f : α) (hf : f ∈ fundCircuitErase I₂ X e)
    (hmin : ∀ g ∈ fundCircuitErase I₂ X e, π f ≤ π g) : pbar I₂ X π e = π f := by
  unfold pbar
  have hne : (fundCircuitErase I₂ X e).Nonempty := ⟨f, hf⟩
  rw [if_neg he, if_neg hI, dif_pos hne]
  exact le_antisymm (Finset.inf'_le _ hf) (Finset.le_inf' _ _ hmin)

lemma pbar_ins (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) (hI : I₂ (insert e X)) : pbar I₂ X π e = 0 := by
  unfold pbar
  rw [if_neg he, if_pos hI]

lemma price_notin (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α)
    (he : e ∉ X) : price ε w I₂ X π e = pbar I₂ X π e + ε * w e := by
  unfold price; rw [if_neg he]

open Classical in
/-- All facts about an executed step (Lines 7-14). -/
lemma exec_facts (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₂ : Finset α → Prop)
    (e : α) (s s' : Alg3State α) (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X)
    (hex : Alg3Exec ε w I₂ e s s') :
    I₂ s'.X ∧ e ∈ s'.X ∧ s'.π e = price ε w I₂ s.X s.π e ∧ (∀ x, x ≠ e → s'.π x = s.π x) ∧
      s'.X ⊆ insert e s.X ∧ ε * w e ≤ price ε w I₂ s.X s.π e ∧
      weight s'.π s'.X = weight s.π s.X + ε * w e := by
  obtain ⟨hY, hπ, hrest⟩ := hex
  have hπe : s'.π e = price ε w I₂ s.X s.π e := by rw [hπ]; simp
  have hπx : ∀ x, x ≠ e → s'.π x = s.π x := by intro x hx; rw [hπ]; simp [hx]
  by_cases hI : I₂ (insert e s.X)
  · rw [if_pos hI] at hrest
    have hp : price ε w I₂ s.X s.π e = ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_ins ε w I₂ _ _ _ he hI]; ring
    refine ⟨hrest ▸ hI, hrest ▸ Finset.mem_insert_self _ _, hπe, hπx, hrest ▸ le_rfl,
      hp ▸ le_rfl, ?_⟩
    rw [hrest]
    unfold weight
    rw [Finset.sum_insert he, hπe, hp]
    rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ hx)))]
    ring
  · rw [if_neg hI] at hrest
    obtain ⟨f, hf, hmin, hX'⟩ := hrest
    have hfX : f ∈ s.X := (Finset.mem_filter.mp hf).1
    have hfe : f ≠ e := fun h => he (h ▸ hfX)
    have hp : price ε w I₂ s.X s.π e = s.π f + ε * w e := by
      rw [price_notin ε w I₂ _ _ _ he, pbar_swap ε w I₂ _ _ _ he hI f hf hmin]
    have hfI : I₂ ((insert e s.X).erase f) := (Finset.mem_filter.mp hf).2
    have hpf := (hX.2 f hfX).1
    have hwf := hw f
    refine ⟨hX' ▸ hfI, hX' ▸ Finset.mem_erase.mpr ⟨hfe.symm, Finset.mem_insert_self _ _⟩, hπe, hπx,
      hX' ▸ Finset.erase_subset _ _, ?_, ?_⟩
    · rw [hp]; nlinarith
    · rw [hX', Finset.erase_insert_of_ne hfe.symm]
      unfold weight
      have hne : e ∉ s.X.erase f := fun h => he (Finset.mem_of_mem_erase h)
      rw [Finset.sum_insert hne, hπe, hp]
      rw [Finset.sum_congr rfl (fun x hx => hπx x (fun h => he (h ▸ Finset.mem_of_mem_erase hx)))]
      rw [Finset.sum_erase_eq_sub hfX]
      ring

open Classical in
lemma step_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (e : α) (s s' : Alg3State α)
    (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X) (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s') :
    Inv ε w I₂ s'.X s'.π ∧ s'.X ⊆ insert e s.X := by
  rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hX he hex
    have hq : 0 < roundUp ε (w e - price ε w I₂ s.X s.π e) := by
      have := hc.2.1
      rw [← hc.1] at this
      exact this
    have hlt := (roundUp_pos_iff ε _ hε).mp hq
    refine ⟨⟨h1, fun x hx => ?_⟩, h5⟩
    by_cases hxe : x = e
    · subst hxe
      rw [h3]; exact ⟨h6, by linarith⟩
    · have := h5 hx
      have hxs : x ∈ s.X := by
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h hxe
        · exact h
      rw [h4 x hxe]; exact hX.2 x hxs
  · exact ⟨hX, Finset.subset_insert _ _⟩

lemma scan_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (Xs : Finset α) (πs : α → ℝ) (l : List α) (s s'' : Alg3State α)
    (hscan : Alg3Scan ε w I₁ I₂ Xs πs l s s'') :
    l.Nodup → (∀ e ∈ l, e ∉ s.X) → Inv ε w I₂ s.X s.π →
      Inv ε w I₂ s''.X s''.π ∧ s''.X ⊆ s.X ∪ l.toFinset := by
  induction hscan with
  | nil s => intro _ _ h; exact ⟨h, Finset.subset_union_left⟩
  | cons e l s s' s'' hstep hrest ih =>
    intro hnd hnot hinv
    have hnd' := List.nodup_cons.mp hnd
    have he : e ∉ s.X := hnot e (List.mem_cons_self)
    obtain ⟨hinv', hsub⟩ := step_inv ε hε w hw I₁ I₂ Xs πs e s s' hinv he hstep
    have hnot' : ∀ x ∈ l, x ∉ s'.X := by
      intro x hx hxX
      rcases Finset.mem_insert.mp (hsub hxX) with h | h
      · exact hnd'.1 (h ▸ hx)
      · exact hnot x (List.mem_cons_of_mem _ hx) h
    obtain ⟨h1, h2⟩ := ih hnd'.2 hnot' hinv'
    refine ⟨h1, fun x hx => ?_⟩
    rcases Finset.mem_union.mp (h2 hx) with h | h
    · rcases Finset.mem_insert.mp (hsub h) with rfl | h'
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ h'
    · exact Finset.mem_union_right _ (by simp at h ⊢; exact Or.inr h)

lemma roundStart_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (X : Finset α) (π : α → ℝ)
    (h : Alg3RoundStart ε w I₁ I₂ X π) : Inv ε w I₂ X π := by
  induction h with
  | init π₀ => exact ⟨hI₂.1.1, by simp⟩
  | next X π s' _ hround ih =>
    obtain ⟨l, hnd, hmem, hscan⟩ := hround
    exact (scan_inv ε hε w hw I₁ I₂ X π l _ _ hscan hnd
      (fun e he => (hmem e).mp he) ih).1

lemma partial_inv (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₁ I₂ : Finset α → Prop) (hI₂ : IsMatroid I₂) (Xs : Finset α) (πs : α → ℝ)
    (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs) (l : List α) (s : Alg3State α)
    (hs : Alg3Partial ε w I₁ I₂ Xs πs l s) :
    Inv ε w I₂ s.X s.π ∧ s.X ⊆ Xs ∪ l.toFinset := by
  obtain ⟨hnd, hnot, hscan⟩ := hs
  exact scan_inv ε hε w hw I₁ I₂ Xs πs l _ _ hscan hnd hnot
    (roundStart_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart)

end AuctionMatroidInt.Dev.Alg3

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.L55

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.L51

variable {α : Type*} [Fintype α] [DecidableEq α]

open Classical in
lemma pbar_nonneg_aux (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e)
    (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (hinv : Inv ε w I₂ X π) (e : α) :
    0 ≤ pbar I₂ X π e := by
  unfold pbar
  have hπ : ∀ x ∈ X, 0 ≤ π x := fun x hx => by
    have := (hinv.2 x hx).1
    have := hw x
    nlinarith
  split_ifs with h1 h2 h3
  · exact hπ e h1
  · exact le_rfl
  · obtain ⟨f, hf, hfmin⟩ := Finset.exists_mem_eq_inf' h3 π
    rw [hfmin]
    exact hπ f ((Finset.mem_filter.mp hf).1)
  · exact le_rfl

end AuctionMatroidInt.Dev.L55

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.L55
  AuctionMatroidInt.Dev.L51

end AuctionMatroidInt
end

section
set_option autoImplicit false

namespace AuctionMatroidInt.Dev.Span

open CombOpt.MatroidPolytope AuctionMatroidInt AuctionMatroidInt.Dev.Alg3
  AuctionMatroidInt.Dev.Basic AuctionMatroidInt.Dev.Conv AuctionMatroidInt.Dev.L55

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Elements of `X` with price at least `z`. -/
noncomputable def Zs (X : Finset α) (π : α → ℝ) (z : ℝ) : Finset α := X.filter (fun x => z ≤ π x)

/-- If `X` is independent and `X + e` is not (loopless), some `X + e - g` is independent. -/
lemma exists_circuit_elt (I : Finset α → Prop) (hI : IsMatroid I) (hL : Loopless I) (X : Finset α)
    (e : α) (hX : I X) (he : e ∉ X) (hd : ¬ I (insert e X)) :
    ∃ g ∈ X, I ((insert e X).erase g) := by
  obtain ⟨B, hB, heB⟩ := exists_basis_extend I (insert e X) {e} (hL e)
    (by simp)
  have hXb : IsBasisOf I (insert e X) X := by
    refine ⟨Finset.subset_insert _ _, hX, ?_⟩
    intro J' hXJ hJA hJ
    by_contra hne
    apply hd
    have : J' = insert e X := by
      apply Finset.Subset.antisymm hJA
      intro x hx
      by_cases hxX : x ∈ X
      · exact hXJ hxX
      · have hxe : x = e := by
          rcases Finset.mem_insert.mp hx with h | h
          · exact h
          · exact absurd h hxX
        subst hxe
        by_contra hxJ
        apply hne
        apply Finset.Subset.antisymm _ hXJ
        intro y hy
        rcases Finset.mem_insert.mp (hJA hy) with h | h
        · exact absurd (h ▸ hy) hxJ
        · exact h
    exact this ▸ hJ
  have hcard := hI.2 _ _ _ hB hXb
  have hBne : B ≠ insert e X := fun h => hd (h ▸ hB.2.1)
  obtain ⟨x, hxU, hxB⟩ : ∃ x ∈ insert e X, x ∉ B := by
    by_contra hcon
    push_neg at hcon
    exact hBne (Finset.Subset.antisymm hB.1 hcon)
  have hBsub : B ⊆ (insert e X).erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ hy), hB.1 hy⟩
  have hcard2 : ((insert e X).erase x).card = X.card := by
    rw [Finset.card_erase_of_mem hxU, Finset.card_insert_of_notMem he]; simp
  have hBeq : B = (insert e X).erase x :=
    Finset.eq_of_subset_of_card_le hBsub (by rw [hcard2, hcard])
  refine ⟨x, ?_, hBeq ▸ hB.2.1⟩
  rcases Finset.mem_insert.mp hxU with h | h
  · exact absurd (h ▸ heB (Finset.mem_singleton_self e)) hxB
  · exact h

open Classical in
/-- Paper's equivalence (4): `p̄(e') ≥ z ⇔ e' ∈ span(X_{≥z})`. -/
lemma four (I : Finset α → Prop) (hI : IsMatroid I) (hL : Loopless I) (X : Finset α) (π : α → ℝ)
    (hX : I X) (hπ : ∀ x ∈ X, 0 < π x) (z : ℝ) (hz : 0 < z) (e' : α) :
    z ≤ pbar I X π e' ↔ e' ∈ (toM I hI).closure ((Zs X π z : Finset α) : Set α) := by
  set M := toM I hI with hM
  have hXi : M.Indep (X : Set α) := (toM_indep I hI X).mpr hX
  have hZX : ((Zs X π z : Finset α) : Set α) ⊆ (X : Set α) := by
    intro x hx
    exact_mod_cast (Finset.mem_filter.mp (by exact_mod_cast hx : x ∈ Zs X π z)).1
  by_cases he : e' ∈ X
  · have hp : pbar I X π e' = π e' := by unfold pbar; rw [if_pos he]
    rw [hp]
    constructor
    · intro h
      apply M.subset_closure _ (by simp [hM, toM_E])
      exact_mod_cast Finset.mem_filter.mpr ⟨he, h⟩
    · intro h
      by_contra hlt
      push_neg at hlt
      have hsub : ((Zs X π z : Finset α) : Set α) ⊆ (X : Set α) \ {e'} := by
        intro x hx
        refine ⟨hZX hx, ?_⟩
        intro hxe
        have hx' : x ∈ Zs X π z := by exact_mod_cast hx
        have := (Finset.mem_filter.mp hx').2
        rw [Set.mem_singleton_iff] at hxe
        rw [hxe] at this
        linarith
      exact hXi.notMem_closure_sdiff_of_mem (by exact_mod_cast he) (M.closure_mono hsub h)
  · by_cases hins : I (insert e' X)
    · have hp : pbar I X π e' = 0 := by unfold pbar; rw [if_neg he, if_pos hins]
      rw [hp]
      constructor
      · intro h; linarith
      · intro h
        exfalso
        have hind : M.Indep (insert e' (X : Set α)) := by
          have := (toM_indep I hI (insert e' X)).mpr hins
          simpa using this
        have := (hXi.notMem_closure_iff_of_notMem (by exact_mod_cast he)).mpr hind
        exact this (M.closure_mono hZX h)
    · obtain ⟨g0, hg0, hg0I⟩ := exists_circuit_elt I hI hL X e' hX he hins
      have hne : (fundCircuitErase I X e').Nonempty := ⟨g0, Finset.mem_filter.mpr ⟨hg0, hg0I⟩⟩
      have hp : pbar I X π e' = (fundCircuitErase I X e').inf' hne π := by
        unfold pbar; rw [if_neg he, if_neg hins, dif_pos hne]
      rw [hp]
      have hdep : e' ∈ M.closure (X : Set α) := by
        rw [hXi.mem_closure_iff_of_notMem (by exact_mod_cast he)]
        rw [Matroid.dep_iff]
        refine ⟨fun h => hins ?_, by simp [hM, toM_E]⟩
        have : M.Indep ((insert e' X : Finset α) : Set α) := by simpa using h
        exact (toM_indep I hI _).mp this
      have hset : ∀ g, (((insert e' X).erase g : Finset α) : Set α) = insert e' (X : Set α) \ {g} := by
        intro g; simp [Finset.coe_erase, Finset.coe_insert]
      have hmemC : ∀ g, g ∈ M.fundCircuit e' (X : Set α) ↔ I ((insert e' X).erase g) := by
        intro g
        rw [hXi.mem_fundCircuit_iff hdep (by exact_mod_cast he), ← toM_indep I hI, hset]
      have hC := hXi.fundCircuit_isCircuit hdep (by exact_mod_cast he)
      constructor
      · intro h
        have hsub : M.fundCircuit e' (X : Set α) \ {e'} ⊆ ((Zs X π z : Finset α) : Set α) := by
          intro g hg
          obtain ⟨hgC, hge⟩ := hg
          have hgX : g ∈ X := by
            rcases Set.mem_insert_iff.mp (Matroid.fundCircuit_subset_insert M e' (X : Set α) hgC)
              with h1 | h1
            · exact absurd h1 hge
            · exact_mod_cast h1
          have hgI := (hmemC g).mp hgC
          have := (Finset.le_inf'_iff hne π).mp h g (Finset.mem_filter.mpr ⟨hgX, hgI⟩)
          exact_mod_cast Finset.mem_filter.mpr ⟨hgX, this⟩
        exact M.closure_mono hsub
          (hC.mem_closure_sdiff_singleton_of_mem (Matroid.mem_fundCircuit M e' _))
      · intro h
        refine (Finset.le_inf'_iff hne π).mpr (fun g hg => ?_)
        obtain ⟨hgX, hgI⟩ := Finset.mem_filter.mp hg
        by_contra hlt
        push_neg at hlt
        have hsub : ((Zs X π z : Finset α) : Set α) ⊆ (X : Set α) \ {g} := by
          intro x hx
          refine ⟨hZX hx, ?_⟩
          intro hxe
          have hx' : x ∈ Zs X π z := by exact_mod_cast hx
          have := (Finset.mem_filter.mp hx').2
          rw [Set.mem_singleton_iff] at hxe
          rw [hxe] at this
          linarith
        have hXg : M.Indep ((X : Set α) \ {g}) := hXi.subset Set.diff_subset
        have hnot : e' ∉ (X : Set α) \ {g} := fun h' => he (by exact_mod_cast h'.1)
        have hind : M.Indep (insert e' ((X : Set α) \ {g})) := by
          have := (toM_indep I hI _).mpr hgI
          rw [hset] at this
          rw [Set.insert_diff_singleton_comm (by rintro rfl; exact he hgX)]
          exact this
        exact ((hXg.notMem_closure_iff_of_notMem hnot).mpr hind) (M.closure_mono hsub h)

lemma inv_pos' {ε : ℝ} (hε : 0 < ε) {w : α → ℝ} (hw : ∀ e, 0 < w e) {I₂ : Finset α → Prop}
    {X : Finset α} {π : α → ℝ} (h : Inv ε w I₂ X π) : ∀ x ∈ X, 0 < π x := by
  intro x hx
  have := (h.2 x hx).1
  have := hw x
  nlinarith

lemma roundUp_mono (ε : ℝ) (hε : 0 < ε) {u v : ℝ} (h : u ≤ v) : roundUp ε u ≤ roundUp ε v := by
  by_cases hu : 0 < u
  · have hv : 0 < v := lt_of_lt_of_le hu h
    unfold roundUp
    rw [if_pos hu, if_pos hv]
    have h1 : (1 : ℝ) < 1 + ε := by linarith
    apply zpow_le_zpow_right₀ h1.le
    apply Int.ceil_mono
    exact Real.logb_le_logb_of_le h1 hu h
  · unfold roundUp
    rw [if_neg hu]
    split_ifs
    · exact (zpow_pos (by linarith) _).le
    · exact le_rfl

lemma price_eq (ε : ℝ) (w : α → ℝ) (I₂ : Finset α → Prop) (X : Finset α) (π : α → ℝ) (e : α) :
    price ε w I₂ X π e = pbar I₂ X π e + if e ∈ X then 0 else ε * w e := by
  unfold price pbar
  by_cases h : e ∈ X
  · simp [h]
  · simp only [h, if_false]

open Classical in
/-- Monotonicity of `p̄` through one executed step. -/
lemma pbar_mono_step (ε : ℝ) (hε : 0 < ε) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₂ : Finset α → Prop)
    (hI : IsMatroid I₂) (hL : Loopless I₂) (e : α) (s s' : Alg3State α)
    (hX : Inv ε w I₂ s.X s.π) (he : e ∉ s.X) (hex : Alg3Exec ε w I₂ e s s')
    (hX' : Inv ε w I₂ s'.X s'.π) (e' : α) : pbar I₂ s.X s.π e' ≤ pbar I₂ s'.X s'.π e' := by
  set a := pbar I₂ s.X s.π e' with ha
  by_cases ha0 : a ≤ 0
  · exact ha0.trans (pbar_nonneg_aux ε hε w hw I₂ s'.X s'.π hX' e')
  push_neg at ha0
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hX he hex
  set M := toM I₂ hI with hM
  have hold := (four I₂ hI hL s.X s.π hX.1 (inv_pos' hε hw hX) a ha0 e').mp le_rfl
  refine ((four I₂ hI hL s'.X s'.π hX'.1 (inv_pos' hε hw hX') a ha0 e').mpr ?_)
  have hsubcl : (((Zs s.X s.π a : Finset α)) : Set α) ⊆ M.closure ((Zs s'.X s'.π a : Finset α) : Set α) := by
    intro x hx
    have hx' : x ∈ Zs s.X s.π a := by exact_mod_cast hx
    obtain ⟨hxX, hxa⟩ := Finset.mem_filter.mp hx'
    have hxe : x ≠ e := fun h => he (h ▸ hxX)
    by_cases hxX' : x ∈ s'.X
    · apply M.subset_closure _ (by simp [hM, toM_E])
      have : x ∈ Zs s'.X s'.π a := Finset.mem_filter.mpr ⟨hxX', by rw [h4 x hxe]; exact hxa⟩
      exact_mod_cast this
    · -- the swapped-out element
      obtain ⟨_, _, hrest⟩ := hex
      by_cases hI' : I₂ (insert e s.X)
      · rw [if_pos hI'] at hrest
        exact absurd (hrest ▸ Finset.mem_insert_of_mem hxX) hxX'
      · rw [if_neg hI'] at hrest
        obtain ⟨f, hf, hmin, hX'eq⟩ := hrest
        have hfX : f ∈ s.X := (Finset.mem_filter.mp hf).1
        have hxf : x = f := by
          by_contra hne
          apply hxX'
          rw [hX'eq]
          exact Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem hxX⟩
        subst hxf
        -- fundamental circuit of e in X
        have hXi : M.Indep (s.X : Set α) := (toM_indep I₂ hI s.X).mpr hX.1
        have hdep : e ∈ M.closure (s.X : Set α) := by
          rw [hXi.mem_closure_iff_of_notMem (by exact_mod_cast he), Matroid.dep_iff]
          refine ⟨fun h => hI' ?_, by simp [hM, toM_E]⟩
          have : M.Indep ((insert e s.X : Finset α) : Set α) := by simpa using h
          exact (toM_indep I₂ hI _).mp this
        have hset : ∀ g, (((insert e s.X).erase g : Finset α) : Set α) =
            insert e (s.X : Set α) \ {g} := by
          intro g; simp [Finset.coe_erase, Finset.coe_insert]
        have hmemC : ∀ g, g ∈ M.fundCircuit e (s.X : Set α) ↔ I₂ ((insert e s.X).erase g) := by
          intro g
          rw [hXi.mem_fundCircuit_iff hdep (by exact_mod_cast he), ← toM_indep I₂ hI, hset]
        have hC := hXi.fundCircuit_isCircuit hdep (by exact_mod_cast he)
        have hfC : x ∈ M.fundCircuit e (s.X : Set α) := (hmemC x).mpr (Finset.mem_filter.mp hf).2
        have hsub : M.fundCircuit e (s.X : Set α) \ {x} ⊆ ((Zs s'.X s'.π a : Finset α) : Set α) := by
          intro g hg
          obtain ⟨hgC, hgf⟩ := hg
          have hgf' : g ≠ x := hgf
          by_cases hge : g = e
          · subst hge
            have hgX' : g ∈ s'.X := h2
            have : g ∈ Zs s'.X s'.π a := by
              refine Finset.mem_filter.mpr ⟨hgX', ?_⟩
              rw [h3]
              rw [price_eq, if_neg he]
              rw [pbar_swap ε w I₂ _ _ _ he hI' x hf hmin]
              have : a ≤ s.π x := hxa
              have := hw g
              nlinarith
            exact_mod_cast this
          · have hgX : g ∈ s.X := by
              rcases Set.mem_insert_iff.mp (Matroid.fundCircuit_subset_insert M e (s.X : Set α) hgC)
                with h' | h'
              · exact absurd h' hge
              · exact_mod_cast h'
            have hgI := (hmemC g).mp hgC
            have hgfc : g ∈ fundCircuitErase I₂ s.X e := Finset.mem_filter.mpr ⟨hgX, hgI⟩
            have hgX' : g ∈ s'.X := by
              rw [hX'eq]; exact Finset.mem_erase.mpr ⟨hgf', Finset.mem_insert_of_mem hgX⟩
            have : g ∈ Zs s'.X s'.π a := by
              refine Finset.mem_filter.mpr ⟨hgX', ?_⟩
              rw [h4 g hge]
              exact hxa.trans (hmin g hgfc)
            exact_mod_cast this
        exact M.closure_mono hsub (hC.mem_closure_sdiff_singleton_of_mem hfC)
  have := M.closure_mono hsubcl
  have hcc : M.closure (M.closure ((Zs s'.X s'.π a : Finset α) : Set α)) =
      M.closure ((Zs s'.X s'.π a : Finset α) : Set α) := M.closure_closure _
  exact hcc ▸ M.closure_mono hsubcl hold

end AuctionMatroidInt.Dev.Span

namespace AuctionMatroidInt

open CombOpt.MatroidPolytope AuctionMatroidInt.Dev.Alg3 AuctionMatroidInt.Dev.Span

theorem chk_lemma_5_3 {α : Type*} [Fintype α] [DecidableEq α] (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε < 1) (w : α → ℝ) (hw : ∀ e, 0 < w e) (I₁ I₂ : Finset α → Prop)
    (hI₁ : CombOpt.MatroidPolytope.IsMatroid I₁) (hI₂ : CombOpt.MatroidPolytope.IsMatroid I₂)
    (hL₁ : Loopless I₁) (hL₂ : Loopless I₂)
    (Xs : Finset α) (πs : α → ℝ) (hstart : Alg3RoundStart ε w I₁ I₂ Xs πs)
    (l : List α) (s : Alg3State α) (hs : Alg3Partial ε w I₁ I₂ Xs πs l s)
    (e : α) (he : e ∉ Xs) (hel : e ∉ l) (s' : Alg3State α)
    (hstep : Alg3Step ε w I₁ I₂ Xs πs e s s') (e' : α) :
    pbar I₂ s.X s.π e' ≤ pbar I₂ s'.X s'.π e' ∧
      price ε w I₂ s.X s.π e' ≤ price ε w I₂ s'.X s'.π e' ∧
      utility ε w I₂ s'.X s'.π e' ≤ utility ε w I₂ s.X s.π e' := by
  obtain ⟨hinv, hsub⟩ := partial_inv ε hε w hw I₁ I₂ hI₂ Xs πs hstart l s hs
  have heX : e ∉ s.X := by
    intro h
    rcases Finset.mem_union.mp (hsub h) with h' | h'
    · exact he h'
    · exact hel (List.mem_toFinset.mp h')
  have hprice : price ε w I₂ s.X s.π e' ≤ price ε w I₂ s'.X s'.π e' →
      utility ε w I₂ s'.X s'.π e' ≤ utility ε w I₂ s.X s.π e' := by
    intro h
    unfold utility
    exact roundUp_mono ε hε (by linarith)
  rcases hstep with ⟨hc, hex⟩ | ⟨_, rfl⟩
  · obtain ⟨hinv', _⟩ := step_inv ε hε w hw I₁ I₂ Xs πs e s s' hinv heX (Or.inl ⟨hc, hex⟩)
    have hpb := pbar_mono_step ε hε w hw I₂ hI₂ hL₂ e s s' hinv heX hex hinv' e'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exec_facts ε hε w hw I₂ e s s' hinv heX hex
    have hpr : price ε w I₂ s.X s.π e' ≤ price ε w I₂ s'.X s'.π e' := by
      rw [price_eq ε w I₂ s.X s.π e', price_eq ε w I₂ s'.X s'.π e']
      by_cases hxX : e' ∈ s.X
      · by_cases hxX' : e' ∈ s'.X
        · simp only [hxX, hxX', if_true]; linarith
        · simp only [hxX, hxX', if_true, if_false]
          have := hw e'
          nlinarith
      · by_cases hxX' : e' ∈ s'.X
        · have hee : e' = e := by
            rcases Finset.mem_insert.mp (h5 hxX') with h | h
            · exact h
            · exact absurd h hxX
          subst hee
          have : price ε w I₂ s.X s.π e' = price ε w I₂ s'.X s'.π e' := by
            unfold price at h3 ⊢
            rw [if_pos hxX', h3]
          rw [← price_eq, ← price_eq]; exact this.le
        · simp only [hxX, hxX', if_false]; linarith
    exact ⟨hpb, hpr, hprice hpr⟩
  · exact ⟨le_rfl, le_rfl, le_rfl⟩

end AuctionMatroidInt
end

theorem solution : type_of% @AuctionMatroidInt.chk_lemma_5_3 := @AuctionMatroidInt.chk_lemma_5_3
