-- Prove2me | solution 1 for MatroidProphetKW.Single.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-19T02:06:40.309484+00:00
-- url     : https://prove2.me/submissions/86960e16-979c-40cc-9599-ddc54add6adf

import Mathlib
import Definitions.hex_fb.hex_02.Def_MatroidProphetKW_Single_Setting
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Hall.Finite
set_option autoImplicit false

open Set

theorem disjoint_exchange_injection {α : Type*} [DecidableEq α] (M : Matroid α)
    (A R V : Finset α) (hAR : Disjoint A R) (hAV : Disjoint A V)
    (hB : M.IsBase (↑(A ∪ R) : Set α)) (hV : M.Indep (↑(A ∪ V) : Set α)) :
    ∃ f : V → α, Function.Injective f ∧
      ∀ x : V, f x ∈ R ∧ x.val ∉ R.erase (f x) ∧ M.IsBase (↑(insert x.val A ∪ R.erase (f x)) : Set α) := by
  classical
  let B : Set α := ↑(A ∪ R)
  let t : V → Finset α := fun x => R.filter (fun r => r ∈ M.fundCircuit x.val B)
  have hxE (x : V) : x.val ∈ M.E :=
    hV.subset_ground (Finset.mem_union_right A x.property)
  have hxA (x : V) : x.val ∉ A := fun h => Finset.disjoint_left.mp hAV h x.property
  have cardHall (S : Finset V) : S.card ≤ (S.biUnion t).card := by
    let U := S.image Subtype.val
    let N := S.biUnion t
    have hU : U ⊆ V := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact y.property
    have hN : N ⊆ R := by
      intro x hx
      obtain ⟨y, _, hy⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hy).1
    have hAu : Disjoint A U := Finset.disjoint_of_subset_right hU hAV
    have hAn : Disjoint A N := Finset.disjoint_of_subset_right hN hAR
    have hANground : (↑(A ∪ N) : Set α) ⊆ M.E := by
      intro z hz
      apply hB.subset_ground
      rcases Finset.mem_union.mp hz with ha | hn
      · exact Finset.mem_union_left R ha
      · exact Finset.mem_union_right A (hN hn)
    have hI : M.Indep (↑(A ∪ U) : Set α) := hV.subset (by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_union] at hx ⊢
      exact hx.imp id (fun h => hU h))
    have hcl : (↑(A ∪ U) : Set α) ⊆ M.closure (↑(A ∪ N) : Set α) := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact M.subset_closure _ hANground (Finset.mem_union_left N hx)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases hyB : y.val ∈ B
      · have hyR : y.val ∈ R := by
          exact (Finset.mem_union.mp hyB).resolve_left (hxA y)
        have hNt : y.val ∈ N :=
          Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hyR, M.mem_fundCircuit _ _⟩⟩
        exact M.subset_closure _ hANground (Finset.mem_union_right A hNt)
      · have cir := hB.fundCircuit_isCircuit (hxE y) hyB
        apply M.closure_subset_closure ?_ (cir.mem_closure_sdiff_singleton_of_mem (M.mem_fundCircuit _ _))
        intro z hz
        have hbz := M.fundCircuit_subset_insert y.val B hz.1
        have hzB : z ∈ B := by
          exact (Set.mem_insert_iff.mp hbz).resolve_left (by simpa using hz.2)
        rcases Finset.mem_union.mp hzB with ha | hr
        · exact Finset.mem_union_left N ha
        · exact Finset.mem_union_right A
            (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hr, hz.1⟩⟩)
    have hcard := (hI.encard_le_eRk_of_subset hcl).trans
      ((M.eRk_closure_eq _).trans_le (M.eRk_le_encard _))
    simp only [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] at hcard
    rw [Finset.card_union_of_disjoint hAu, Finset.card_union_of_disjoint hAn,
      Finset.card_image_of_injective S Subtype.val_injective] at hcard
    exact Nat.le_of_add_le_add_left hcard
  obtain ⟨f, hf, ht⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp cardHall
  refine ⟨f, hf, fun x => ⟨(Finset.mem_filter.mp (ht x)).1, ?_⟩⟩
  have hfR := (Finset.mem_filter.mp (ht x)).1
  have hfC := (Finset.mem_filter.mp (ht x)).2
  have hfA : f x ∉ A := fun h => Finset.disjoint_left.mp hAR h hfR
  by_cases hxB : x.val ∈ B
  · have hfx : f x = x.val := by
      rwa [Matroid.fundCircuit_eq_of_mem (M := M) hxB, Set.mem_singleton_iff] at hfC
    refine ⟨by simp [hfx], ?_⟩
    have hxR : x.val ∈ R := hfx ▸ hfR
    have heq : insert x.val A ∪ R.erase (f x) = A ∪ R := by
      rw [hfx]
      ext y
      by_cases hy : y = x.val
      · subst y
        simp [hxR]
      · simp [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, hy]
    rw [heq]
    exact hB
  refine ⟨fun hx => hxB (Finset.mem_union_right A (Finset.mem_of_mem_erase hx)), ?_⟩
  have hclB : x.val ∈ M.closure B := by rw [hB.closure_eq]; exact hxE x
  have hSwap := hB.exchange_isBase_of_indep'
    (show f x ∈ B from Finset.mem_union_right A hfR) hxB
    ((hB.indep.mem_fundCircuit_iff hclB hxB).mp hfC)
  have hneq : x.val ≠ f x := fun h => hxB (h.symm ▸ (show f x ∈ B from Finset.mem_union_right A hfR))
  convert hSwap using 1
  ext y
  simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_erase, Set.mem_union,
    Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe]
  constructor
  · rintro ((rfl | ha) | ⟨hr, hn⟩)
    · exact ⟨Or.inl rfl, hneq⟩
    · exact ⟨Or.inr (Or.inl ha), fun h => hfA (h ▸ ha)⟩
    · exact ⟨Or.inr (Or.inr hr), hn⟩
  · rintro ⟨rfl | ha | hr, hn⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ⟨hr, hn⟩


open Set
open MatroidProphetKW.Single

private theorem maxBase_isBase_local {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (w : α → ℝ) : M.IsBase (↑(maxBase M w) : Set α) := by
  classical
  have hm := (Finset.exists_max_image (bases M) (wt w) (bases_nonempty M)).choose_spec.1
  simpa [bases, maxBase] using hm

private theorem remainder_nonempty_local {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (w : α → ℝ) (A : Finset α) (hA : M.Indep (↑A : Set α)) :
    (remCands M A w).Nonempty := by
  classical
  obtain ⟨D, hD, hAD, hDAB⟩ := hA.exists_isBase_subset_union_isBase (maxBase_isBase_local M w)
  let F := (Set.toFinite D).toFinset
  have hF : (↑F : Set α) = D := Set.Finite.coe_toFinset _
  have hAF : A ⊆ F := by
    intro x hx
    change x ∈ (↑F : Set α)
    rw [hF]
    exact hAD hx
  have hrest : F \ A ⊆ maxBase M w \ A := by
    intro x hx
    obtain ⟨hxF,hxA⟩ := Finset.mem_sdiff.mp hx
    have hxD : x ∈ D := by rw [← hF]; exact hxF
    exact Finset.mem_sdiff.mpr ⟨(hDAB hxD).resolve_left hxA,hxA⟩
  have hUnion : A ∪ (F \ A) = F := by
    ext x
    by_cases hx : x ∈ A
    · simp [hx,hAF hx]
    · simp [hx]
  refine ⟨F \ A, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hrest, by rwa [hUnion,hF]⟩

private theorem remainder_opt_local {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (w : α → ℝ) (A : Finset α) (hA : M.Indep (↑A : Set α)) :
    Rset M A w ∈ remCands M A w ∧
      ∀ T ∈ remCands M A w, wt w T ≤ wt w (Rset M A w) := by
  classical
  have h := remainder_nonempty_local M w A hA
  unfold Rset
  rw [dif_pos h]
  exact (Finset.exists_max_image (remCands M A w) (wt w) h).choose_spec

theorem solution {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (_hE : M.E = Set.univ) (w' : α → ℝ) (hw' : ∀ x, 0 ≤ w' x)
    (A V : Finset α) (hdisj : Disjoint A V) (hAV : M.Indep (↑(A ∪ V) : Set α)) :
    ∑ x ∈ V, (wt w' (Rset M A w') - wt w' (Rset M (insert x A) w')) ≤ wt w' (Rset M A w') := by
  classical
  let R := Rset M A w'
  have hA : M.Indep (↑A : Set α) := hAV.subset (fun _ hx => Finset.mem_union_left V hx)
  have hR := (remainder_opt_local M w' A hA).1
  have hRS : R ⊆ maxBase M w' \ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
  have hB : M.IsBase (↑(A ∪ R) : Set α) := (Finset.mem_filter.mp hR).2
  have hAR : Disjoint A R :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp (hRS h2)).2 h1)
  obtain ⟨f, hf, hfR⟩ := disjoint_exchange_injection M A R V hAR hdisj hB hAV
  have hbound (x : V) :
      wt w' R - wt w' (Rset M (insert x.val A) w') ≤ w' (f x) := by
    obtain ⟨hfmem,hxnot,hB'⟩ := hfR x
    have hi : M.Indep (↑(insert x.val A) : Set α) :=
      hB'.indep.subset (fun _ hx => Finset.mem_union_left _ hx)
    have hr : R.erase (f x) ∈ remCands M (insert x.val A) w' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hB'⟩
      intro z hz
      obtain ⟨hzf,hzR⟩ := Finset.mem_erase.mp hz
      obtain ⟨hzB,hzA⟩ := Finset.mem_sdiff.mp (hRS hzR)
      refine Finset.mem_sdiff.mpr ⟨hzB, ?_⟩
      rw [Finset.mem_insert]
      refine not_or.mpr ⟨?_,hzA⟩
      exact fun hzx => hxnot (hzx ▸ hz)
    have hopt := (remainder_opt_local M w' (insert x.val A) hi).2 _ hr
    have he : wt w' (R.erase (f x)) + w' (f x) = wt w' R := by
      exact Finset.sum_erase_add _ _ hfmem
    linarith
  change (∑ x ∈ V, (wt w' R - wt w' (Rset M (insert x A) w'))) ≤ wt w' R
  rw [← Finset.sum_attach]
  calc
    _ ≤ ∑ x ∈ V.attach, w' (f x) := Finset.sum_le_sum (fun x _ => hbound x)
    _ = ∑ y ∈ V.attach.image f, w' y :=
      (Finset.sum_image (fun _ _ _ _ h => hf h)).symm
    _ ≤ wt w' R := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro y hy
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
        exact (hfR x).1
      · exact fun i _ _ => hw' i
