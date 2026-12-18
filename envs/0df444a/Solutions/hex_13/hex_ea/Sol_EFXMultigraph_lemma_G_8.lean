-- Prove2me | solution 1 for EFXMultigraph.lemma_G_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:54:33.670832+00:00
-- url     : https://prove2.me/submissions/0bb01f22-51e5-46fe-9de8-9d3ca54647b0

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Theorems.hex_c4.hex_06.Thm_EFXMultigraph_observation_2_1

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PkgG8

open EFXMultigraph

variable {n m : ℕ}

lemma mem_Eij {Γ : Multigraph n m} {i j : Fin n} {g : Fin m} :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g
  simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h
  exact Γ.loopless g (h ▸ Sym2.mk_isDiag_iff.mpr rfl)

lemma mem_E_iff {Γ : Multigraph n m} {i : Fin n} {g : Fin m} : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma eq_of_mem_Eij_E {Γ : Multigraph n m} {i j l : Fin n} {g : Fin m} (hg : g ∈ Γ.Eij i j)
    (hl : g ∈ Γ.E l) : l = i ∨ l = j := by
  rw [mem_E_iff, mem_Eij.mp hg] at hl
  simpa using hl

lemma Eij_sub_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg
  rw [mem_E_iff, mem_Eij.mp hg]
  exact Sym2.mem_mk_left _ _

lemma mem_Eij_of_E {Γ : Multigraph n m} {i l : Fin n} {g : Fin m} (hi : g ∈ Γ.E i)
    (hl : g ∈ Γ.E l) (hne : l ≠ i) : g ∈ Γ.Eij i l := by
  rw [mem_E_iff] at hi
  obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.mp hi
  have hg : g ∈ Γ.Eij i j := mem_Eij.mpr hj
  rcases eq_of_mem_Eij_E hg hl with h | h
  · exact absurd h hne
  · exact h ▸ hg

lemma Eij_disj (Γ : Multigraph n m) {r i j : Fin n} (h : i ≠ j) :
    Disjoint (Γ.Eij r i) (Γ.Eij r j) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  rw [mem_Eij] at h1 h2
  rw [h1] at h2
  rcases Sym2.eq_iff.mp h2 with ⟨-, h3⟩ | ⟨h3, h4⟩
  · exact h h3
  · exact h (h4.trans h3)

lemma inter_E_eq (Γ : Multigraph n m) (i : Fin n) (S : Finset (Fin m)) :
    S ∩ Γ.E i = Finset.univ.biUnion (fun j => S ∩ Γ.Eij i j) := by
  ext g
  simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_E_iff, mem_Eij]
  constructor
  · rintro ⟨hS, hi⟩
    obtain ⟨j, hj⟩ := Sym2.mem_iff_exists.mp hi
    exact ⟨j, hS, hj⟩
  · rintro ⟨j, hS, hj⟩
    exact ⟨hS, by rw [hj]; exact Sym2.mem_mk_left _ _⟩

/-- Piecewise comparison over the edge classes `E_{i,j}` (iterated Observation 2.1). -/
lemma pw (I : MultigraphInstance n m) (i : Fin n) (hi : IsCancelable (I.v i))
    (S T : Finset (Fin m))
    (h : ∀ j, I.v i (S ∩ I.graph.Eij i j) ≤ I.v i (T ∩ I.graph.Eij i j)) :
    I.v i S ≤ I.v i T := by
  rw [I.supported i S, I.supported i T, inter_E_eq, inter_E_eq]
  have key : ∀ J : Finset (Fin n), I.v i (J.biUnion fun j => S ∩ I.graph.Eij i j) ≤
      I.v i (J.biUnion fun j => T ∩ I.graph.Eij i j) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert j J hj ih =>
      rw [Finset.biUnion_insert, Finset.biUnion_insert]
      refine observation_2_1 I.toFairDivisionInstance i hi _ _ _ _ (h j) ih ?_
      rw [Finset.disjoint_left]
      intro g hg hg'
      have hgE : g ∈ I.graph.Eij i j := by
        rcases Finset.mem_union.mp hg with h | h <;> exact (Finset.mem_inter.mp h).2
      obtain ⟨j', hj', hg2⟩ : ∃ j' ∈ J, g ∈ I.graph.Eij i j' := by
        simp only [Finset.mem_union, Finset.mem_biUnion] at hg'
        rcases hg' with ⟨j', h1, h2⟩ | ⟨j', h1, h2⟩ <;> exact ⟨j', h1, (Finset.mem_inter.mp h2).2⟩
      have hne : j ≠ j' := fun e => hj (e ▸ hj')
      exact Finset.disjoint_left.mp (Eij_disj I.graph hne) hgE hg2
  exact key _

variable {I : MultigraphInstance n m}

lemma a_sub (U : UnitBundles I) (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub (U : UnitBundles I) (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma Aset_inter (U : UnitBundles I) (X : Alloc n m) (r j : Fin n) (hj : j ≠ r) :
    Aset U X r ∩ I.graph.Eij r j =
      if X r ∩ I.graph.Eij r j = ∅ then
        (if X j ∩ I.graph.Eij r j = ∅ then U.a r j else I.graph.Eij r j \ X j) else ∅ := by
  ext g
  constructor
  · intro hg
    obtain ⟨hA, hE⟩ := Finset.mem_inter.mp hg
    simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and] at hA
    rcases hA with ⟨j', ⟨-, h1, h2⟩, hga⟩ | ⟨j', ⟨-, h1, h2⟩, hga⟩
    · have hgE' : g ∈ I.graph.Eij r j' := a_sub U r j' hga
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj I.graph hne) hgE' hE
      subst this
      simp [h1, h2, hga]
    · have hgE' : g ∈ I.graph.Eij r j' := (Finset.mem_sdiff.mp hga).1
      have : j' = j := by
        by_contra hne; exact Finset.disjoint_left.mp (Eij_disj I.graph hne) hgE' hE
      subst this
      rw [if_pos h1, if_neg (Finset.nonempty_iff_ne_empty.mp h2)]
      exact hga
  · intro hg
    split_ifs at hg with h1 h2
    · refine Finset.mem_inter.mpr ⟨?_, a_sub U r j hg⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inl ⟨j, ⟨hj, h1, h2⟩, hg⟩
    · refine Finset.mem_inter.mpr ⟨?_, (Finset.mem_sdiff.mp hg).1⟩
      simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact Or.inr ⟨j, ⟨hj, h1, Finset.nonempty_iff_ne_empty.mpr h2⟩, hg⟩
    · simp at hg

lemma Aset_sub_E (U : UnitBundles I) (X : Alloc n m) (r : Fin n) :
    Aset U X r ⊆ I.graph.E r := by
  intro g hg
  simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and] at hg
  rcases hg with ⟨j, -, hga⟩ | ⟨j, -, hga⟩
  · exact Eij_sub_E _ r j (a_sub U r j hga)
  · exact Eij_sub_E _ r j (Finset.mem_sdiff.mp hga).1

lemma sdiff_eq_of_part {E A B Y : Finset (Fin m)} (hcov : A ∪ B = E) (hd : Disjoint A B)
    (hY : Y ∩ E = A) : E \ Y = B := by
  ext g
  constructor
  · rintro hg
    obtain ⟨hE, hnY⟩ := Finset.mem_sdiff.mp hg
    rw [← hcov] at hE
    rcases Finset.mem_union.mp hE with h | h
    · exfalso; rw [← hY] at h; exact hnY (Finset.mem_inter.mp h).1
    · exact h
  · intro hg
    have hE : g ∈ E := hcov ▸ Finset.mem_union_right _ hg
    refine Finset.mem_sdiff.mpr ⟨hE, fun hgY => ?_⟩
    have : g ∈ A := hY ▸ Finset.mem_inter.mpr ⟨hgY, hE⟩
    exact Finset.disjoint_left.mp hd this hg

/-- The complement in `E_{q,j}` of a nonempty unit bundle held by `j`. -/
lemma compl_unit (U : UnitBundles I) (X : Alloc n m) (q j : Fin n) (hqj : q ≠ j)
    (hU : UnitaryFor U X j) (hne : (X j ∩ I.graph.Eij q j).Nonempty) :
    ∃ B, (B = U.a q j ∨ B = U.b j q) ∧ I.graph.Eij q j \ X j = B ∧ Disjoint (X j) B := by
  have hc : I.graph.Eij q j = I.graph.Eij j q := Eij_comm _ _ _
  rcases hU.1 q hqj with h | h | h <;> simp only [Holds] at h
  · refine ⟨U.b j q, Or.inr rfl, ?_, ?_⟩
    · rw [hc]; exact sdiff_eq_of_part (U.cover j q) (U.disjoint j q) h
    · rw [Finset.disjoint_left]; intro g hg hgb
      have : g ∈ U.a j q := h ▸ Finset.mem_inter.mpr ⟨hg, b_sub U j q hgb⟩
      exact Finset.disjoint_left.mp (U.disjoint j q) this hgb
  · refine ⟨U.a q j, Or.inl rfl, ?_, ?_⟩
    · have h' : X j ∩ I.graph.Eij q j = U.b q j := by rw [hc]; exact h
      exact sdiff_eq_of_part (by rw [Finset.union_comm]; exact U.cover q j)
        (U.disjoint q j).symm h'
    · rw [Finset.disjoint_left]; intro g hg hga
      have : g ∈ U.b q j := by
        rw [← hc] at h
        exact h ▸ Finset.mem_inter.mpr ⟨hg, a_sub U q j hga⟩
      exact Finset.disjoint_left.mp (U.disjoint q j) hga this
  · exfalso; rw [hc, h] at hne; simp at hne

lemma disj_alloc (X : Alloc n m) (hO : IsOrientation I.graph X) {i j : Fin n}
    {B : Finset (Fin m)} (hB : B ⊆ I.graph.Eij i j) (hi : Disjoint (X i) B)
    (hj : Disjoint (X j) B) : Disjoint B (allocated X) := by
  rw [Finset.disjoint_left]
  intro g hgB hg
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg
  obtain ⟨l, hl⟩ := hg
  rcases eq_of_mem_Eij_E (hB hgB) (hO.2 l hl) with rfl | rfl
  · exact Finset.disjoint_left.mp hi hl hgB
  · exact Finset.disjoint_left.mp hj hl hgB


section F2

variable (U : UnitBundles I) (X : Alloc n m) (p q : Fin n)

lemma upd_p : updateF2 U X p q p = (X p \ U.b p q) ∪ U.a p q := by simp [updateF2]

lemma upd_q (hpq : p ≠ q) : updateF2 U X p q q = Aset U X q ∪ U.b p q := by
  simp [updateF2, Function.update_of_ne hpq.symm]

lemma upd_o {a : Fin n} (hp : a ≠ p) (hq : a ≠ q) : updateF2 U X p q a = X a := by
  simp [updateF2, Function.update_of_ne hp, Function.update_of_ne hq]

lemma upd_p_inter {j : Fin n} (hj : j ≠ q) :
    updateF2 U X p q p ∩ I.graph.Eij p j = X p ∩ I.graph.Eij p j := by
  rw [upd_p]
  ext g
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  have hd := Eij_disj I.graph (r := p) hj
  constructor
  · rintro ⟨h | h, hE⟩
    · exact ⟨h.1, hE⟩
    · exact absurd (a_sub U p q h) (Finset.disjoint_left.mp hd hE)
  · rintro ⟨h, hE⟩
    exact ⟨Or.inl ⟨h, fun hb => Finset.disjoint_left.mp hd hE (b_sub U p q hb)⟩, hE⟩

lemma upd_p_inter_q : updateF2 U X p q p ∩ I.graph.Eij p q = U.a p q := by
  rw [upd_p]; ext g
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨h | h, hE⟩
    · rw [← U.cover p q] at hE
      rcases Finset.mem_union.mp hE with h' | h'
      · exact h'
      · exact absurd h' h.2
    · exact h
  · intro h; exact ⟨Or.inr h, a_sub U p q h⟩

variable {U X p q}

lemma Xq_nonempty (hI : I.Cancelable) (hH : IsHeightOne U X) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) : (X q).Nonempty := by
  obtain ⟨⟨hO, hUn, -, hBas⟩, -⟩ := hH
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hpq' : p ≠ q := hpq.1
  have hXq : X q = U.a q p := hBas p q hpq
  have haqp : U.a q p = ∅ := hXq ▸ hemp
  have hc : I.graph.Eij q p = I.graph.Eij p q := Eij_comm _ _ _
  have hXp : X p ∩ I.graph.Eij p q = ∅ := by
    rcases (hUn p).1 q hpq'.symm with h | h | h <;> simp only [Holds] at h
    · exfalso
      have : U.a p q ⊆ X p := fun g hg => (Finset.mem_inter.mp (h ▸ hg : g ∈ X p ∩ _)).1
      exact absurd (I.mono p _ _ this) (not_le.mpr hpq.2)
    · exfalso
      have hb : U.b q p = I.graph.Eij q p := by rw [← U.cover q p, haqp, Finset.empty_union]
      have : U.a p q ⊆ X p := by
        intro g hg
        have hgE : g ∈ I.graph.Eij p q := a_sub U p q hg
        have : g ∈ X p ∩ I.graph.Eij p q := by rw [h, hb, hc]; exact hgE
        exact (Finset.mem_inter.mp this).1
      exact absurd (I.mono p _ _ this) (not_le.mpr hpq.2)
    · exact h
  have key : I.v q (Aset U X q ∪ U.b p q) ≤ I.v q (X q) := by
    apply pw I q (hI q)
    intro j
    rw [hemp, Finset.empty_inter]
    have hunit : ∀ B, U.IsUnit B → Disjoint B (allocated X) → I.v q B ≤ I.v q ∅ := by
      intro B hB hd; rw [← hemp]; exact (hUn q).2 B hB hd
    by_cases hjq : j = q
    · rw [hjq, Eij_self, Finset.inter_empty]
    by_cases hjp : j = p
    · rw [hjp]
      have hA : Aset U X q ∩ I.graph.Eij q p = ∅ := by
        rw [Aset_inter U X q p hpq', if_pos (by rw [hemp]; simp), if_pos (by rw [hc]; exact hXp),
          haqp]
      have : (Aset U X q ∪ U.b p q) ∩ I.graph.Eij q p = U.b p q := by
        rw [Finset.union_inter_distrib_right, hA, Finset.empty_union, hc]
        exact Finset.inter_eq_left.mpr (b_sub U p q)
      rw [this]
      refine hunit _ ⟨p, q, hpq', Or.inr rfl⟩ (disj_alloc X hO (b_sub U p q) ?_ ?_)
      · rw [Finset.disjoint_left]; intro g hg hgb
        have : g ∈ X p ∩ I.graph.Eij p q := Finset.mem_inter.mpr ⟨hg, b_sub U p q hgb⟩
        rw [hXp] at this; simp at this
      · rw [hemp]; exact Finset.disjoint_empty_left _
    · have hb : U.b p q ∩ I.graph.Eij q j = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        refine Finset.disjoint_of_subset_left (b_sub U p q) ?_
        rw [← hc]; exact Eij_disj I.graph (r := q) (Ne.symm hjp)
      rw [Finset.union_inter_distrib_right, hb, Finset.union_empty, Aset_inter U X q j hjq,
        if_pos (by rw [hemp]; simp)]
      split_ifs with h2
      · refine hunit _ ⟨q, j, Ne.symm hjq, Or.inl rfl⟩ (disj_alloc X hO (a_sub U q j) ?_ ?_)
        · rw [hemp]; exact Finset.disjoint_empty_left _
        · rw [Finset.disjoint_left]; intro g hg hga
          have : g ∈ X j ∩ I.graph.Eij q j := Finset.mem_inter.mpr ⟨hg, a_sub U q j hga⟩
          rw [h2] at this; simp at this
      · obtain ⟨B, hB, hEq, hdB⟩ := compl_unit U X q j (Ne.symm hjq) (hUn j)
          (Finset.nonempty_iff_ne_empty.mpr h2)
        rw [hEq]
        have hBsub : B ⊆ I.graph.Eij q j := by
          rcases hB with rfl | rfl
          · exact a_sub U q j
          · rw [Eij_comm]; exact b_sub U j q
        refine hunit _ ?_ (disj_alloc X hO hBsub ?_ hdB)
        · rcases hB with rfl | rfl
          · exact ⟨q, j, Ne.symm hjq, Or.inl rfl⟩
          · exact ⟨j, q, hjq, Or.inr rfl⟩
        · rw [hemp]; exact Finset.disjoint_empty_left _
  exact absurd key (not_le.mpr hviol)

lemma val_le (hH : IsHeightOne U X) (hI : I.Cancelable) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) (a : Fin n) :
    I.v a (X a) ≤ I.v a (updateF2 U X p q a) := by
  have hpq' : p ≠ q := hpq.1
  by_cases hap : a = p
  · rw [hap]
    obtain ⟨⟨-, hUn, -, -⟩, -⟩ := hH
    apply pw I p (hI p)
    intro j
    by_cases hjq : j = q
    · rw [hjq, upd_p_inter_q]
      rcases (hUn p).1 q hpq'.symm with h | h | h <;> simp only [Holds] at h <;> rw [h]
      · exact (le_max_right _ _).trans (U.balanced p q).1
      · exact I.mono p _ _ (Finset.empty_subset _)
    · rw [upd_p_inter U X p q hjq]
  · by_cases haq : a = q
    · rw [haq, upd_q U X p q hpq']; exact hviol.le
    · rw [upd_o U X p q hap haq]

lemma resents_of (hH : IsHeightOne U X) (hI : I.Cancelable) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) {a b : Fin n}
    (h : Resents U (updateF2 U X p q) a b) : Resents U X a b :=
  ⟨h.1, lt_of_le_of_lt (val_le hH hI hpq hviol a) h.2⟩

lemma not_res_q (hH : IsHeightOne U X) (hI : I.Cancelable) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) (i : Fin n) :
    ¬ Resents U (updateF2 U X p q) i q := by
  intro h
  by_cases hip : i = p
  · rw [hip] at h
    have : U.a p q ⊆ updateF2 U X p q p := by rw [upd_p]; exact Finset.subset_union_right
    exact absurd (I.mono p _ _ this) (not_le.mpr h.2)
  · have h' := resents_of hH hI hpq hviol h
    have hne := Xq_nonempty hI hH hpq hviol
    obtain ⟨⟨-, -, -, hBas⟩, -⟩ := hH
    obtain ⟨g, hg⟩ := hne
    have h1 : g ∈ I.graph.Eij q i := a_sub U q i (hBas i q h' ▸ hg)
    have h2 : g ∈ I.graph.Eij q p := a_sub U q p (hBas p q hpq ▸ hg)
    exact Finset.disjoint_left.mp (Eij_disj I.graph (r := q) hip) h1 h2

lemma not_res_p (hH : IsHeightOne U X) (hI : I.Cancelable) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) (i : Fin n) :
    ¬ Resents U (updateF2 U X p q) i p := by
  intro h
  exact hH.2 i p q (resents_of hH hI hpq hviol h) hpq


lemma Aq_inter_p (hH : IsHeightOne U X) (hI : I.Cancelable) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) :
    Aset U X q ∩ I.graph.Eij q p = ∅ := by
  have hne := Xq_nonempty hI hH hpq hviol
  have hXq : X q = U.a q p := hH.1.2.2.2 p q hpq
  rw [Aset_inter U X q p hpq.1, if_neg]
  intro h
  rw [Finset.inter_eq_left.mpr (hXq ▸ a_sub U q p)] at h
  exact hne.ne_empty h

lemma Xq_inter_ne (hH : IsHeightOne U X) (hpq : Resents U X p q) {j : Fin n} (hj : j ≠ p) :
    X q ∩ I.graph.Eij q j = ∅ := by
  have hXq : X q = U.a q p := hH.1.2.2.2 p q hpq
  rw [← Finset.disjoint_iff_inter_eq_empty, hXq]
  exact Finset.disjoint_of_subset_left (a_sub U q p) (Eij_disj I.graph (r := q) (Ne.symm hj))

lemma alloc_sub (hH : IsHeightOne U X) (hpq : Resents U X p q) :
    allocated X ⊆ allocated (updateF2 U X p q) := by
  have hpq' : p ≠ q := hpq.1
  have hXq : X q = U.a q p := hH.1.2.2.2 p q hpq
  intro g hg
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg ⊢
  obtain ⟨l, hl⟩ := hg
  by_cases hlp : l = p
  · rw [hlp] at hl
    by_cases hb : g ∈ U.b p q
    · exact ⟨q, by rw [upd_q U X p q hpq']; exact Finset.mem_union_right _ hb⟩
    · exact ⟨p, by rw [upd_p]; exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl, hb⟩)⟩
  by_cases hlq : l = q
  · rw [hlq, hXq] at hl
    have hE : g ∈ I.graph.Eij p q := by rw [Eij_comm]; exact a_sub U q p hl
    rw [← U.cover p q] at hE
    rcases Finset.mem_union.mp hE with h | h
    · exact ⟨p, by rw [upd_p]; exact Finset.mem_union_right _ h⟩
    · exact ⟨q, by rw [upd_q U X p q hpq']; exact Finset.mem_union_right _ h⟩
  · exact ⟨l, by rw [upd_o U X p q hlp hlq]; exact hl⟩

lemma heightOne' (hH : IsHeightOne U X) (hI : I.Cancelable) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) :
    IsHeightOne U (updateF2 U X p q) := by
  have hpq' : p ≠ q := hpq.1
  have hR : ∀ a b, Resents U (updateF2 U X p q) a b → Resents U X a b :=
    fun a b h => resents_of hH hI hpq hviol h
  have hAqp := Aq_inter_p hH hI hpq hviol
  obtain ⟨⟨hO, hUn, hRF, hBas⟩, h2⟩ := id hH
  have hXq : X q = U.a q p := hBas p q hpq
  have dP : ∀ l, l ≠ p → l ≠ q → Disjoint (updateF2 U X p q p) (X l) := by
    intro l hlp hlq
    rw [upd_p, Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_of_subset_left Finset.sdiff_subset (hO.1 (Ne.symm hlp)), ?_⟩
    rw [Finset.disjoint_left]; intro g hga hgl
    rcases eq_of_mem_Eij_E (a_sub U p q hga) (hO.2 l hgl) with h | h
    · exact hlp h
    · exact hlq h
  have dQ : ∀ l, l ≠ p → l ≠ q → Disjoint (updateF2 U X p q q) (X l) := by
    intro l hlp hlq
    rw [upd_q U X p q hpq', Finset.disjoint_union_left]
    constructor
    · rw [Finset.disjoint_left]; intro g hgA hgl
      have hgE : g ∈ I.graph.Eij q l :=
        mem_Eij_of_E (Aset_sub_E U X q hgA) (hO.2 l hgl) hlq
      have hmem : g ∈ Aset U X q ∩ I.graph.Eij q l := Finset.mem_inter.mpr ⟨hgA, hgE⟩
      rw [Aset_inter U X q l hlq] at hmem
      split_ifs at hmem with h1 h2
      · have : g ∈ X l ∩ I.graph.Eij q l := Finset.mem_inter.mpr ⟨hgl, hgE⟩
        rw [h2] at this; simp at this
      · exact (Finset.mem_sdiff.mp hmem).2 hgl
      · simp at hmem
    · rw [Finset.disjoint_left]; intro g hgb hgl
      rcases eq_of_mem_Eij_E (b_sub U p q hgb) (hO.2 l hgl) with h | h
      · exact hlp h
      · exact hlq h
  have dPQ : Disjoint (updateF2 U X p q p) (updateF2 U X p q q) := by
    rw [upd_p, upd_q U X p q hpq', Finset.disjoint_union_left, Finset.disjoint_union_right,
      Finset.disjoint_union_right]
    have hA : ∀ g, g ∈ I.graph.Eij q p → g ∉ Aset U X q := by
      intro g hgE hgA
      have : g ∈ Aset U X q ∩ I.graph.Eij q p := Finset.mem_inter.mpr ⟨hgA, hgE⟩
      rw [hAqp] at this; simp at this
    refine ⟨⟨?_, Finset.sdiff_disjoint⟩, ?_, U.disjoint p q⟩
    · rw [Finset.disjoint_left]; intro g hg hgA
      exact hA g (mem_Eij_of_E (Aset_sub_E U X q hgA)
        (hO.2 p (Finset.mem_sdiff.mp hg).1) hpq') hgA
    · rw [Finset.disjoint_left]; intro g hg hgA
      exact hA g (by rw [Eij_comm]; exact a_sub U p q hg) hgA
  refine ⟨⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b hab
    by_cases hap : a = p
    · subst hap
      by_cases hbq : b = q
      · subst hbq; exact dPQ
      · rw [upd_o U X a q (Ne.symm hab) hbq]; exact dP b (Ne.symm hab) hbq
    by_cases haq : a = q
    · subst haq
      by_cases hbp : b = p
      · subst hbp; exact dPQ.symm
      · rw [upd_o U X p a hbp (Ne.symm hab)]; exact dQ b hbp (Ne.symm hab)
    rw [upd_o U X p q hap haq]
    by_cases hbp : b = p
    · subst hbp; exact (dP a hap haq).symm
    by_cases hbq : b = q
    · subst hbq; exact (dQ a hap haq).symm
    rw [upd_o U X p q hbp hbq]; exact hO.1 hab
  · intro a
    by_cases hap : a = p
    · subst hap
      rw [upd_p]
      exact Finset.union_subset (Finset.sdiff_subset.trans (hO.2 a))
        ((a_sub U a q).trans (Eij_sub_E _ a q))
    by_cases haq : a = q
    · subst haq
      rw [upd_q U X p a hpq']
      exact Finset.union_subset (Aset_sub_E U X a)
        ((b_sub U p a).trans (by rw [Eij_comm]; exact Eij_sub_E _ a p))
    rw [upd_o U X p q hap haq]; exact hO.2 a
  · intro i
    refine ⟨?_, ?_⟩
    · intro j hji
      simp only [Holds]
      by_cases hip : i = p
      · subst hip
        by_cases hjq : j = q
        · subst hjq; exact Or.inl (upd_p_inter_q U X i j)
        · rw [upd_p_inter U X i q hjq]; exact (hUn i).1 j hji
      by_cases hiq : i = q
      · subst hiq
        by_cases hjp : j = p
        · subst hjp
          refine Or.inr (Or.inl ?_)
          rw [upd_q U X j i hpq', Finset.union_inter_distrib_right, hAqp, Finset.empty_union,
            Eij_comm]
          exact Finset.inter_eq_left.mpr (b_sub U j i)
        · have hb : U.b p i ∩ I.graph.Eij i j = ∅ := by
            rw [← Finset.disjoint_iff_inter_eq_empty]
            refine Finset.disjoint_of_subset_left (b_sub U p i) ?_
            rw [Eij_comm]; exact Eij_disj I.graph (r := i) (Ne.symm hjp)
          rw [upd_q U X p i hpq', Finset.union_inter_distrib_right, hb, Finset.union_empty,
            Aset_inter U X i j hji, if_pos (Xq_inter_ne hH hpq hjp)]
          split_ifs with h2
          · exact Or.inl rfl
          · obtain ⟨B, hB, hEq, -⟩ := compl_unit U X i j (Ne.symm hji) (hUn j)
              (Finset.nonempty_iff_ne_empty.mpr h2)
            rw [hEq]
            rcases hB with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
      rw [upd_o U X p q hip hiq]; exact (hUn i).1 j hji
    · intro B hB hd
      exact ((hUn i).2 B hB (Finset.disjoint_of_subset_right (alloc_sub hH hpq) hd)).trans
        (val_le hH hI hpq hviol i)
  · refine SimpleGraph.IsAcyclic.anti ?_ hRF.1
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab ⊢
    exact ⟨hab.1, hab.2.imp (hR a b) (hR b a)⟩
  · exact fun a b h1 h2' => hRF.2 a b (hR a b h1) (hR b a h2')
  · intro i j h
    have hjp : j ≠ p := fun e => not_res_p hH hI hpq hviol i (e ▸ h)
    have hjq : j ≠ q := fun e => not_res_q hH hI hpq hviol i (e ▸ h)
    rw [upd_o U X p q hjp hjq]; exact hBas i j (hR i j h)
  · exact fun a b c h1 h2' => h2 a b c (hR a b h1) (hR b c h2')


lemma sdiff_congr {E Y Y' : Finset (Fin m)} (h : Y ∩ E = Y' ∩ E) : E \ Y = E \ Y' := by
  ext g
  have := congrArg (g ∈ ·) h
  simp only [Finset.mem_inter, eq_iff_iff] at this
  simp only [Finset.mem_sdiff]
  tauto

lemma piece_congr {A A' W Z E : Finset (Fin m)} (h : A' ∩ E = A ∩ E) :
    ((A' \ W) ∪ Z) ∩ E = ((A \ W) ∪ Z) ∩ E := by
  ext g
  have := congrArg (g ∈ ·) h
  simp only [Finset.mem_inter, eq_iff_iff] at this
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  tauto

lemma Adom (hH : IsHeightOne U X) (hI : I.Cancelable) (hpq : Resents U X p q)
    (hviol : I.v q (X q) < I.v q (Aset U X q ∪ U.b p q)) {r : Fin n} (hrp : r ≠ p)
    (hrq : r ≠ q) (W Z : Finset (Fin m)) (hW : Disjoint W (I.graph.Eij r q))
    (hZ : Disjoint Z (I.graph.Eij r q)) :
    I.v r ((Aset U (updateF2 U X p q) r \ W) ∪ Z) ≤ I.v r ((Aset U X r \ W) ∪ Z) := by
  have hpq' : p ≠ q := hpq.1
  have hXr : updateF2 U X p q r = X r := upd_o U X p q hrp hrq
  apply pw I r (hI r)
  intro j
  by_cases hjq : j = q
  · rw [hjq]
    have e : ∀ A : Finset (Fin m), ((A \ W) ∪ Z) ∩ I.graph.Eij r q = A ∩ I.graph.Eij r q := by
      intro A; ext g
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨h | h, hE⟩
        · exact ⟨h.1, hE⟩
        · exact absurd hE (Finset.disjoint_left.mp hZ h)
      · rintro ⟨h, hE⟩
        exact ⟨Or.inl ⟨h, fun hw => Finset.disjoint_left.mp hW hw hE⟩, hE⟩
    rw [e, e, Aset_inter U _ r q (Ne.symm hrq), Aset_inter U X r q (Ne.symm hrq), hXr]
    have hXqr : X q ∩ I.graph.Eij r q = ∅ := by
      rw [Eij_comm]; exact Xq_inter_ne hH hpq hrp
    by_cases h1 : X r ∩ I.graph.Eij r q = ∅
    · rw [if_pos h1, if_pos h1, if_pos hXqr]
      by_cases h2 : updateF2 U X p q q ∩ I.graph.Eij r q = ∅
      · rw [if_pos h2]
      · rw [if_neg h2]
        have haqr : U.a q r ⊆ updateF2 U X p q q := by
          have hA : Aset U X q ∩ I.graph.Eij q r = U.a q r := by
            rw [Aset_inter U X q r hrq, if_pos (Xq_inter_ne hH hpq hrp), if_pos]
            rw [Eij_comm]; exact h1
          rw [upd_q U X p q hpq', ← hA]
          exact Finset.inter_subset_left.trans Finset.subset_union_left
        have hsub : I.graph.Eij r q \ updateF2 U X p q q ⊆ U.b q r := by
          intro g hg
          obtain ⟨hE, hn⟩ := Finset.mem_sdiff.mp hg
          rw [Eij_comm, ← U.cover q r] at hE
          rcases Finset.mem_union.mp hE with h | h
          · exact absurd (haqr h) hn
          · exact h
        exact (I.mono r _ _ hsub).trans ((le_max_right _ _).trans (U.balanced r q).1)
    · rw [if_neg h1, if_neg h1]
  · apply le_of_eq
    congr 1
    apply piece_congr
    by_cases hjr : j = r
    · rw [hjr, Eij_self, Finset.inter_empty, Finset.inter_empty]
    have hXj : updateF2 U X p q j ∩ I.graph.Eij r j = X j ∩ I.graph.Eij r j := by
      by_cases hjp : j = p
      · rw [hjp, Eij_comm]; exact upd_p_inter U X p q hrq
      · rw [upd_o U X p q hjp hjq]
    rw [Aset_inter U _ r j hjr, Aset_inter U X r j hjr, hXr, hXj, sdiff_congr hXj]

end F2

/-- If `k → r` in a height-one allocation and `x ≠ r` is resented, then `a_{r,x} ⊆ A_r(X)`. -/
lemma ar_sub (U : UnitBundles I) (X : Alloc n m) (hH : IsHeightOne U X) {k r x : Fin n}
    (hkr : Resents U X k r) (hxr : x ≠ r) (hx : IsResented U X x) :
    U.a r x ⊆ Aset U X r ∩ I.graph.Eij r x := by
  obtain ⟨y, hyx⟩ := hx
  have hXr : X r = U.a r k := hH.1.2.2.2 k r hkr
  have hXx : X x = U.a x y := hH.1.2.2.2 y x hyx
  have hxk : x ≠ k := fun e => hH.2 y x r hyx (e ▸ hkr)
  have hyr : y ≠ r := fun e => hH.2 k r x hkr (e ▸ hyx)
  rw [Aset_inter U X r x hxr]
  have h1 : X r ∩ I.graph.Eij r x = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty, hXr]
    exact Finset.disjoint_of_subset_left (a_sub U r k) (Eij_disj I.graph (Ne.symm hxk))
  have h2 : X x ∩ I.graph.Eij r x = ∅ := by
    rw [← Finset.disjoint_iff_inter_eq_empty, hXx, Eij_comm]
    exact Finset.disjoint_of_subset_left (a_sub U x y) (Eij_disj I.graph hyr)
  rw [if_pos h1, if_pos h2]

lemma mem_Dset {U : UnitBundles I} {X : Alloc n m} {r : Fin n} {g : Fin m}
    (h : g ∈ Dset U X r) : ∃ y, IsResented U X y ∧ g ∈ U.b y r ∧ g ∈ I.graph.Eij r y := by
  simp only [Dset, Finset.mem_biUnion, resentedSet, Finset.mem_filter, Finset.mem_univ,
    true_and] at h
  obtain ⟨y, hy, hg⟩ := h
  exact ⟨y, hy, hg, by rw [Eij_comm]; exact b_sub U y r hg⟩

end EFXMultigraph.PkgG8

open EFXMultigraph EFXMultigraph.PkgG8 in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (k u v : Fin n) (hFP : FP1and3to8 U X k u v) (p q : Fin n)
    (hF2 : F2Pre U X p q) :
    FP1and3to8 U (updateF2 U X p q) k u v ∧
      (resentedSet U (updateF2 U X p q)).card < (resentedSet U X).card := by
  unfold FP1and3to8 at hFP ⊢
  obtain ⟨h1, h3, h4, h5, h6, h7, h8⟩ := hFP
  obtain ⟨hH, hpq, hviol, -⟩ := hF2
  have hpq' : p ≠ q := hpq.1
  have hR : ∀ a b, Resents U (updateF2 U X p q) a b → Resents U X a b :=
    fun a b h => resents_of hH hI hpq hviol h
  have hne := Xq_nonempty hI hH hpq hviol
  have hXq : X q = U.a q p := hH.1.2.2.2 p q hpq
  have hkp : k ≠ p := by
    intro e
    rw [e] at h6
    exact absurd (h6 q hpq) (not_le.mpr hviol)
  have hup : u ≠ p := fun e => h4.1.2.1 q (e ▸ hpq)
  have hvq : v ≠ q := fun e => h4.1.1 ⟨p, e ▸ hpq⟩
  have hkq : k ≠ q := by
    intro e
    rw [e] at h3
    refine h3 p (Ne.symm hup) ⟨hXq ▸ hne, ?_⟩
    show X q ∩ I.graph.Eij q p = U.a q p
    rw [hXq]; exact Finset.inter_eq_left.mpr (a_sub U q p)
  have huq : u ≠ q := by
    intro e
    have hXqv : X q = U.a q v := e ▸ h4.1.2.2.1
    have hvp : v = p := by
      by_contra hvp
      obtain ⟨g, hg⟩ := hne
      have g1 : g ∈ I.graph.Eij q v := a_sub U q v (hXqv ▸ hg)
      have g2 : g ∈ I.graph.Eij q p := a_sub U q p (hXq ▸ hg)
      exact Finset.disjoint_left.mp (Eij_disj I.graph (r := q) hvp) g1 g2
    rw [e, hvp] at h5
    unfold FP5 at h5
    have hk' : k ≠ q := hkq
    refine absurd (le_trans ?_ h5) (not_le.mpr hviol)
    apply pw I q (hI q)
    intro j
    have hbE : U.b p q ⊆ I.graph.Eij q p := by rw [Eij_comm]; exact b_sub U p q
    by_cases hjk : j = k
    · rw [hjk]
      have hb : U.b p q ∩ I.graph.Eij q k = ∅ := by
        rw [← Finset.disjoint_iff_inter_eq_empty]
        exact Finset.disjoint_of_subset_left hbE (Eij_disj I.graph (r := q) (Ne.symm hkp))
      have hsub : U.a q k ⊆
          ((Aset U X q \ (I.graph.Eij q p ∪ I.graph.Eij q k)) ∪ U.b p q ∪ U.a q k) ∩
            I.graph.Eij q k :=
        Finset.subset_inter Finset.subset_union_right (a_sub U q k)
      refine le_trans ?_ (I.mono q _ _ hsub)
      rw [Finset.union_inter_distrib_right, hb, Finset.union_empty,
        Aset_inter U X q k hk', if_pos (Xq_inter_ne hH hpq hkp)]
      split_ifs with h2
      · exact le_rfl
      · obtain ⟨B, hB, hEq, -⟩ := compl_unit U X q k (Ne.symm hk') (h1.1.2.1 k)
          (Finset.nonempty_iff_ne_empty.mpr h2)
        rw [hEq]
        rcases hB with rfl | rfl
        · exact le_rfl
        · exact (le_max_right _ _).trans (U.balanced q k).1
    · apply I.mono q
      intro g hg
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff] at hg ⊢
      obtain ⟨hg1 | hg1, hgE⟩ := hg
      · refine ⟨Or.inl (Or.inl ⟨hg1, ?_⟩), hgE⟩
        rintro (hp | hk)
        · have : g ∈ Aset U X q ∩ I.graph.Eij q p := Finset.mem_inter.mpr ⟨hg1, hp⟩
          rw [Aq_inter_p hH hI hpq hviol] at this; simp at this
        · exact Finset.disjoint_left.mp (Eij_disj I.graph (r := q) hjk) hgE hk
      · exact ⟨Or.inl (Or.inr hg1), hgE⟩
  have hX'k : updateF2 U X p q k = X k := upd_o U X p q hkp hkq
  have hX'u : updateF2 U X p q u = X u := upd_o U X p q hup huq
  have resSub : resentedSet U (updateF2 U X p q) ⊆ resentedSet U X := by
    intro w hw
    rw [resentedSet, Finset.mem_filter] at hw ⊢
    obtain ⟨-, y, hy⟩ := hw
    exact ⟨Finset.mem_univ _, y, hR y w hy⟩
  have Dsub : ∀ r, Dset U (updateF2 U X p q) r ⊆ Dset U X r := fun r =>
    Finset.biUnion_subset_biUnion_of_subset_left _ resSub
  have hrk : ∀ r, Resents U (updateF2 U X p q) k r → r ≠ p ∧ r ≠ q := fun r h =>
    ⟨fun e => not_res_p hH hI hpq hviol k (e ▸ h), fun e => not_res_q hH hI hpq hviol k (e ▸ h)⟩
  refine ⟨⟨heightOne' hH hI hpq hviol, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro p' hp' hpos
    refine h3 p' hp' ?_
    unfold Possesses Holds at hpos ⊢
    rw [hX'k] at hpos; exact hpos
  · refine ⟨⟨fun ⟨y, hy⟩ => h4.1.1 ⟨y, hR y v hy⟩, fun w hw => h4.1.2.1 w (hR u w hw), ?_,
      h4.1.2.2.2⟩, h4.2⟩
    rw [hX'u]; exact h4.1.2.2.1
  · unfold FP5 at h5 ⊢
    rw [hX'u, Finset.union_assoc]
    rw [Finset.union_assoc] at h5
    refine le_trans (Adom hH hI hpq hviol hup huq _ _ ?_ ?_) h5
    · rw [Finset.disjoint_union_left]
      exact ⟨Eij_disj I.graph (r := u) hvq, Eij_disj I.graph (r := u) hkq⟩
    · rw [Finset.disjoint_union_left]
      refine ⟨Finset.disjoint_of_subset_left (b_sub U v u) ?_,
        Finset.disjoint_of_subset_left (a_sub U u k) (Eij_disj I.graph (r := u) hkq)⟩
      rw [Eij_comm]; exact Eij_disj I.graph (r := u) hvq
  · intro r hkr
    obtain ⟨hrp, hrq⟩ := hrk r hkr
    rw [upd_o U X p q hrp hrq]
    have := Adom hH hI hpq hviol hrp hrq ∅ (U.b k r) (Finset.disjoint_empty_left _)
      (Finset.disjoint_of_subset_left (b_sub U k r)
        (by rw [Eij_comm]; exact Eij_disj I.graph (r := r) hkq))
    simp only [Finset.sdiff_empty] at this
    exact this.trans (h6 r (hR k r hkr))
  · intro j i hji hjk
    rcases h7 j i (hR j i hji) hjk with h | h
    · left
      rw [hX'k]
      exact (I.mono k _ _ (Finset.union_subset_union_right (Dsub k))).trans h
    · right
      unfold Possesses Holds at h ⊢
      rw [hX'k]; exact h
  · intro r j i hkr hw
    obtain ⟨hrp, hrq⟩ := hrk r hkr
    have hkrX := hR k r hkr
    rw [upd_o U X p q hrp hrq]
    by_cases hjR : IsResented U X j
    · -- `j` was resented in `X` (by `p`); it holds nothing in `E_{r,j}`: bound through FP6.
      have hjR' : ¬ IsResented U (updateF2 U X p q) j := hw.1
      have hrR' : IsResented U (updateF2 U X p q) r := ⟨k, hkr⟩
      have hjr : j ≠ r := fun e => hjR' (e ▸ hrR')
      refine le_trans ?_ (h6 r hkrX)
      apply pw I r (hI r)
      intro x
      by_cases hxj : x = j
      · subst hxj
        have hsub : (U.a x r ∪ Dset U (updateF2 U X p q) r) ∩ I.graph.Eij r x ⊆ U.a x r := by
          intro g hg
          obtain ⟨hg1, hgE⟩ := Finset.mem_inter.mp hg
          rcases Finset.mem_union.mp hg1 with h | h
          · exact h
          · exfalso
            obtain ⟨y, hy, -, hgy⟩ := mem_Dset h
            by_cases hyx : y = x
            · exact hjR' (hyx ▸ hy)
            · exact Finset.disjoint_left.mp (Eij_disj I.graph hyx) hgy hgE
        refine (I.mono r _ _ hsub).trans ?_
        refine ((le_max_left _ _).trans (U.balanced r x).1).trans ?_
        exact I.mono r _ _ ((ar_sub U X hH hkrX hjr hjR).trans
          (Finset.inter_subset_inter Finset.subset_union_left (subset_refl _)))
      · by_cases hxR : IsResented U (updateF2 U X p q) x ∧ x ≠ r
        · obtain ⟨hxR, hxr⟩ := hxR
          have hsub : (U.a j r ∪ Dset U (updateF2 U X p q) r) ∩ I.graph.Eij r x ⊆ U.b x r := by
            intro g hg
            obtain ⟨hg1, hgE⟩ := Finset.mem_inter.mp hg
            rcases Finset.mem_union.mp hg1 with h | h
            · exfalso
              have : g ∈ I.graph.Eij r j := by rw [Eij_comm]; exact a_sub U j r h
              exact Finset.disjoint_left.mp (Eij_disj I.graph (Ne.symm hxj)) this hgE
            · obtain ⟨y, -, hgb, hgy⟩ := mem_Dset h
              by_cases hyx : y = x
              · exact hyx ▸ hgb
              · exact absurd hgE (Finset.disjoint_left.mp (Eij_disj I.graph hyx) hgy)
          refine (I.mono r _ _ hsub).trans ?_
          refine ((le_max_right _ _).trans (U.balanced r x).1).trans ?_
          have hxRX : IsResented U X x := by
            obtain ⟨y, hy⟩ := hxR; exact ⟨y, hR y x hy⟩
          exact I.mono r _ _ ((ar_sub U X hH hkrX hxr hxRX).trans
            (Finset.inter_subset_inter Finset.subset_union_left (subset_refl _)))
        · have hemp : (U.a j r ∪ Dset U (updateF2 U X p q) r) ∩ I.graph.Eij r x = ∅ := by
            ext g
            simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
            intro hg1 hgE
            rcases Finset.mem_union.mp hg1 with h | h
            · have : g ∈ I.graph.Eij r j := by rw [Eij_comm]; exact a_sub U j r h
              exact Finset.disjoint_left.mp (Eij_disj I.graph (Ne.symm hxj)) this hgE
            · obtain ⟨y, hy, -, hgy⟩ := mem_Dset h
              by_cases hyx : y = x
              · subst hyx
                refine hxR ⟨hy, ?_⟩
                intro e
                rw [e, Eij_self] at hgE
                simp at hgE
              · exact Finset.disjoint_left.mp (Eij_disj I.graph hyx) hgy hgE
          rw [hemp]
          exact I.mono r _ _ (Finset.empty_subset _)
    · -- `j` was not resented in `X`: then `j` already weak most-resented `i` in `X`.
      have hW : WeakMostResents U X j i := by
        by_cases hip : i = p
        · exfalso
          have hXp' : updateF2 U X p q p = U.a p j := hip ▸ hw.2.2.1
          have hapq : (U.a p q).Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            have := hpq.2
            rw [h] at this
            exact absurd (I.mono p ∅ (X p) (Finset.empty_subset _)) (not_le.mpr this)
          obtain ⟨g, hg⟩ := hapq
          have hg1 : g ∈ U.a p j := by
            rw [← hXp', upd_p]; exact Finset.mem_union_right _ hg
          have hjq : j = q := by
            by_contra hjq
            exact Finset.disjoint_left.mp (Eij_disj I.graph (r := p) hjq) (a_sub U p j hg1)
              (a_sub U p q hg)
          exact hjR ⟨p, hjq ▸ hpq⟩
        by_cases hiq : i = q
        · rw [hiq] at hw ⊢
          by_cases hjp : j = p
          · rw [hjp] at hw ⊢
            exact ⟨hjp ▸ hjR, fun w hw' => hH.2 p q w hpq hw', hXq, hw.2.2.2⟩
          · exfalso
            have hqj : j ≠ q := fun e => hjR ⟨p, e ▸ hpq⟩
            have hX'q : Aset U X q ∪ U.b p q = U.a q j := by
              rw [← upd_q U X p q hpq']; exact hw.2.2.1
            have hunit : U.IsUnit (U.a q j) := ⟨q, j, Ne.symm hqj, Or.inl rfl⟩
            have hdisj : Disjoint (U.a q j) (allocated X) := by
              apply disj_alloc X h1.1.1 (a_sub U q j)
              · exact Finset.disjoint_of_subset_right (a_sub U q j)
                  (Finset.disjoint_iff_inter_eq_empty.mpr (Xq_inter_ne hH hpq hjp))
              · rw [Finset.disjoint_left]
                intro g hgX hga
                have hgE : g ∈ I.graph.Eij q j := a_sub U q j hga
                have hg2 : g ∈ Aset U X q ∪ U.b p q := hX'q ▸ hga
                rcases Finset.mem_union.mp hg2 with h | h
                · have hmem : g ∈ Aset U X q ∩ I.graph.Eij q j := Finset.mem_inter.mpr ⟨h, hgE⟩
                  rw [Aset_inter U X q j hqj, if_pos (Xq_inter_ne hH hpq hjp)] at hmem
                  have hne' : X j ∩ I.graph.Eij q j ≠ ∅ :=
                    Finset.nonempty_iff_ne_empty.mp ⟨g, Finset.mem_inter.mpr ⟨hgX, hgE⟩⟩
                  rw [if_neg hne'] at hmem
                  exact (Finset.mem_sdiff.mp hmem).2 hgX
                · have : g ∈ I.graph.Eij q p := by rw [Eij_comm]; exact b_sub U p q h
                  exact Finset.disjoint_left.mp (Eij_disj I.graph (r := q) hjp) hgE this
            have hle := (h1.1.2.1 q).2 _ hunit hdisj
            rw [← hX'q] at hle
            exact absurd hle (not_le.mpr hviol)
        · have hXi : updateF2 U X p q i = X i := upd_o U X p q hip hiq
          refine ⟨hjR, fun w hw' => hw.2.1 w ⟨hw'.1, by rw [hXi]; exact hw'.2⟩, ?_, hw.2.2.2⟩
          rw [← hXi]; exact hw.2.2.1
      exact (I.mono r _ _ (Finset.union_subset_union_right (Dsub r))).trans (h8 r j i hkrX hW)
  · apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset resSub).mpr ⟨q, ?_, ?_⟩
    · rw [resentedSet, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, p, hpq⟩
    · rw [resentedSet, Finset.mem_filter]
      rintro ⟨-, y, hy⟩
      exact not_res_q hH hI hpq hviol y hy
