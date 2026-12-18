-- Prove2me | solution 1 for EFXMultigraph.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:29:38.156829+00:00
-- url     : https://prove2.me/submissions/0d3af03d-d6f6-40f6-ba0e-39b974b516ea

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_b2.hex_72.Thm_EFXMultigraph_lemma_5_7

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5H

open EFXMultigraph

variable {n m : ℕ}

lemma mem_Eij (Γ : Multigraph n m) (i j : Fin n) (g : Fin m) :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma mem_E (Γ : Multigraph n m) (i : Fin n) (g : Fin m) : g ∈ Γ.E i ↔ i ∈ Γ.ends g := by
  simp [Multigraph.E]

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g; simp only [mem_Eij, Finset.notMem_empty, iff_false]
  intro h; exact Γ.loopless g (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_subset_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg; rw [mem_Eij] at hg; rw [mem_E, hg]; exact Sym2.mem_mk_left _ _

lemma Eij_subset_E' (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E j := by
  rw [Eij_comm]; exact Eij_subset_E Γ j i

lemma Eij_disj (Γ : Multigraph n m) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_Eij] at h1 h2; rw [h1] at h2
  rcases Sym2.eq_iff.1 h2 with ⟨_, h⟩ | ⟨h, h'⟩
  · exact hjk h
  · exact hjk (h'.trans h)

lemma E_disj_Eij (Γ : Multigraph n m) {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) :
    Disjoint (Γ.E i) (Γ.Eij j k) := by
  rw [Finset.disjoint_left]; intro g h1 h2
  rw [mem_E] at h1; rw [mem_Eij] at h2; rw [h2] at h1
  rcases Sym2.mem_iff.1 h1 with h | h
  · exact hij h
  · exact hik h

lemma Eij_inter_eq (Γ : Multigraph n m) {i j k l : Fin n} {g : Fin m}
    (h1 : g ∈ Γ.Eij i j) (h2 : g ∈ Γ.Eij k l) : s(i, j) = s(k, l) := by
  rw [mem_Eij] at h1 h2; rw [← h1, ← h2]

lemma E_eq_biUnion (Γ : Multigraph n m) (i : Fin n) :
    Γ.E i = Finset.univ.biUnion (Γ.Eij i) := by
  ext g; simp only [mem_E, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_Eij]
  constructor
  · intro h; exact ⟨Sym2.Mem.other h, (Sym2.other_spec h).symm⟩
  · rintro ⟨j, hj⟩; rw [hj]; exact Sym2.mem_mk_left _ _

section Val

variable {α : Type*} [DecidableEq α]

lemma cancel_union {v : Finset α → ℝ} (hc : IsCancelable v) {S T : Finset α} :
    ∀ (R : Finset α), Disjoint R (S ∪ T) → v S ≤ v T → v (S ∪ R) ≤ v (T ∪ R) := by
  intro R
  induction R using Finset.induction_on with
  | empty => intro _ h; simpa using h
  | insert g R hg ih =>
    intro hd h
    have hd' : Disjoint R (S ∪ T) := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hd
    have h1 := ih hd' h
    have hgS : g ∉ S ∪ T := Finset.disjoint_left.1 hd (Finset.mem_insert_self _ _)
    by_contra hlt
    push Not at hlt
    have e1 : S ∪ insert g R = insert g (S ∪ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have e2 : T ∪ insert g R = insert g (T ∪ R) := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [e1, e2] at hlt
    have hg' : g ∉ (S ∪ R) ∪ (T ∪ R) := by
      simp only [Finset.mem_union, not_or] at hgS ⊢; exact ⟨⟨hgS.1, hg⟩, hgS.2, hg⟩
    have := hc (S ∪ R) (T ∪ R) g hg' hlt
    linarith

lemma obs21 {v : Finset α → ℝ} (hc : IsCancelable v) {S T Q R : Finset α}
    (hST : v S ≤ v T) (hQR : v Q ≤ v R) (hd : Disjoint (S ∪ T) (Q ∪ R)) :
    v (S ∪ Q) ≤ v (T ∪ R) := by
  have h1 : v (S ∪ Q) ≤ v (T ∪ Q) :=
    cancel_union hc Q (Finset.disjoint_of_subset_left Finset.subset_union_left hd.symm) hST
  have h2 : v (Q ∪ T) ≤ v (R ∪ T) :=
    cancel_union hc T (Finset.disjoint_of_subset_left Finset.subset_union_right hd) hQR
  rw [Finset.union_comm Q T, Finset.union_comm R T] at h2
  linarith

lemma sum_le {ι : Type*} [DecidableEq ι] {v : Finset α → ℝ} (hc : IsCancelable v)
    (f g : ι → Finset α) :
    ∀ (s : Finset ι), (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i ∪ g i) (f j ∪ g j)) →
      (∀ i ∈ s, v (f i) ≤ v (g i)) → v (s.biUnion f) ≤ v (s.biUnion g) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _ _; simp
  | insert a s ha ih =>
    intro hd h
    rw [Finset.biUnion_insert, Finset.biUnion_insert]
    apply obs21 hc (h a (Finset.mem_insert_self _ _))
      (ih (fun i hi j hj hij => hd i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_union, Finset.mem_biUnion] at hx'
    rcases hx' with ⟨j, hj, hxj⟩ | ⟨j, hj, hxj⟩ <;>
    · have hne : a ≠ j := fun h => ha (h ▸ hj)
      exact Finset.disjoint_left.1 (hd a (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) hne) hx (by simp [hxj])

end Val

variable (I : MultigraphInstance n m)

lemma v_inter_E (i : Fin n) (S : Finset (Fin m)) : I.v i S = I.v i (S ∩ I.graph.E i) :=
  I.supported i S

lemma v_mono (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) : I.v i S ≤ I.v i T :=
  I.mono i S T h

lemma comp_le (hI : I.Cancelable) (p : Fin n) (S T : Finset (Fin m))
    (h : ∀ q, I.v p (S ∩ I.graph.Eij p q) ≤ I.v p (T ∩ I.graph.Eij p q)) :
    I.v p S ≤ I.v p T := by
  have hS : S ∩ I.graph.E p = Finset.univ.biUnion (fun q => S ∩ I.graph.Eij p q) := by
    rw [E_eq_biUnion, Finset.inter_biUnion]
  have hT : T ∩ I.graph.E p = Finset.univ.biUnion (fun q => T ∩ I.graph.Eij p q) := by
    rw [E_eq_biUnion, Finset.inter_biUnion]
  rw [v_inter_E I p S, v_inter_E I p T, hS, hT]
  apply sum_le (hI p) _ _ _ _ (fun q _ => h q)
  intro i _ j _ hij
  exact Finset.disjoint_of_subset_left (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right)
    (Finset.disjoint_of_subset_right (Finset.union_subset Finset.inter_subset_right
      Finset.inter_subset_right) (Eij_disj I.graph p hij))

variable {I} (U : UnitBundles I)

lemma a_sub (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left
lemma b_sub (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right
lemma E_sdiff_a (i j : Fin n) : I.graph.Eij i j \ U.a i j = U.b i j := by
  rw [← U.cover i j, Finset.union_sdiff_left]; exact (U.disjoint i j).symm.sdiff_eq_left
lemma E_sdiff_b (i j : Fin n) : I.graph.Eij i j \ U.b i j = U.a i j := by
  rw [← U.cover i j, Finset.union_sdiff_right]; exact (U.disjoint i j).sdiff_eq_left

lemma le_a_ij (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
      I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, U.a_ge_b i j⟩

lemma b_le_ji (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

variable {U}

lemma orient_mem {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n} {g : Fin m}
    (hg : g ∈ I.graph.Eij i j) (hl : g ∈ X l) : l = i ∨ l = j := by
  by_contra h
  push Not at h
  exact Finset.disjoint_left.1 (E_disj_Eij I.graph h.1 h.2) (hO.2 l hl) hg

lemma inter_empty_of_ne {X : Alloc n m} (hO : IsOrientation I.graph X) {i j l : Fin n}
    (hi : l ≠ i) (hj : l ≠ j) : X l ∩ I.graph.Eij i j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hl hg; rcases orient_mem hO hg hl with h | h <;> contradiction

lemma disj_alloc_iff {X : Alloc n m} {B : Finset (Fin m)} :
    Disjoint B (allocated X) ↔ ∀ l, Disjoint B (X l) := by
  simp [allocated, Finset.disjoint_biUnion_right]

lemma unalloc_of {X : Alloc n m} (hO : IsOrientation I.graph X) {i j : Fin n}
    {B : Finset (Fin m)} (hB : B ⊆ I.graph.Eij i j) (hi : Disjoint B (X i))
    (hj : Disjoint B (X j)) : Disjoint B (allocated X) := by
  rw [disj_alloc_iff]; intro l
  by_cases hli : l = i
  · subst hli; exact hi
  by_cases hlj : l = j
  · subst hlj; exact hj
  rw [Finset.disjoint_left]; intro g hgB hgl
  rcases orient_mem hO (hB hgB) hgl with h | h <;> contradiction

lemma isUnit_a {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.a i j) := ⟨i, j, h, Or.inl rfl⟩
lemma isUnit_b {i j : Fin n} (h : i ≠ j) : U.IsUnit (U.b i j) := ⟨i, j, h, Or.inr rfl⟩

lemma b_le_X {X : Alloc n m} (hO : IsOrientation I.graph X) (hU : IsUnitary U X) (i j : Fin n) :
    I.v j (U.b i j) ≤ I.v j (X j) := by
  by_cases hij : i = j
  · subst hij
    have : U.b i i = ∅ := by
      have := b_sub U i i; rw [Eij_self] at this; exact Finset.subset_empty.1 this
    rw [this]; exact I.mono _ _ _ (Finset.empty_subset _)
  rcases (hU j).1 i hij with h | h | h
  · -- X_j ∩ E_{j,i} = a_{j,i}
    have h1 : U.a j i ⊆ X j := by rw [← h]; exact Finset.inter_subset_left
    exact le_trans (le_a_ij U j i).2.1 (I.mono _ _ _ h1)
  · have h1 : U.b i j ⊆ X j := by
      have : X j ∩ I.graph.Eij j i = U.b i j := h
      rw [← this]; exact Finset.inter_subset_left
    exact I.mono _ _ _ h1
  · -- X_j ∩ E_{j,i} = ∅
    rcases (hU i).1 j (Ne.symm hij) with h' | h' | h'
    · -- X_i holds a_{i,j}: b_{i,j} unallocated
      apply (hU j).2 _ (isUnit_b hij)
      apply unalloc_of hO (b_sub U i j)
      · have : X i ∩ I.graph.Eij i j = U.a i j := h'
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ U.a i j := by rw [← this]; exact Finset.mem_inter.2 ⟨hgX, b_sub U i j hgb⟩
        exact Finset.disjoint_left.1 (U.disjoint i j) this hgb
      · have : X j ∩ I.graph.Eij j i = ∅ := h
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, by
          rw [Eij_comm]; exact b_sub U i j hgb⟩
        rw [h] at this; simp at this
    · -- X_i holds b_{j,i}: a_{j,i} unallocated
      have hu : I.v j (U.a j i) ≤ I.v j (X j) := by
        apply (hU j).2 _ (isUnit_a (Ne.symm hij))
        apply unalloc_of hO (a_sub U j i)
        · have : X j ∩ I.graph.Eij j i = ∅ := h
          rw [Finset.disjoint_left]; intro g hga hgX
          have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, a_sub U j i hga⟩
          rw [h] at this; simp at this
        · have : X i ∩ I.graph.Eij i j = U.b j i := h'
          rw [Finset.disjoint_left]; intro g hga hgX
          have : g ∈ U.b j i := by
            rw [← this]; exact Finset.mem_inter.2 ⟨hgX, by rw [Eij_comm]; exact a_sub U j i hga⟩
          exact Finset.disjoint_left.1 (U.disjoint j i) hga this
      exact le_trans (le_a_ij U j i).2.1 hu
    · -- nothing allocated: b_{i,j} unallocated
      apply (hU j).2 _ (isUnit_b hij)
      apply unalloc_of hO (b_sub U i j)
      · have : X i ∩ I.graph.Eij i j = ∅ := h'
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgX, b_sub U i j hgb⟩
        rw [h'] at this; simp at this
      · have : X j ∩ I.graph.Eij j i = ∅ := h
        rw [Finset.disjoint_left]; intro g hgb hgX
        have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨hgX, by
          rw [Eij_comm]; exact b_sub U i j hgb⟩
        rw [h] at this; simp at this

lemma sub_of_holds {X : Alloc n m} {i j : Fin n} {B : Finset (Fin m)}
    (h : Holds I.graph X i j B) : B ⊆ X i := by
  rw [← h]; exact Finset.inter_subset_left

lemma resent_nonempty {X : Alloc n m} (hB : IsBasic U X) {x j : Fin n} (h : Resents U X x j) :
    (U.a j x).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hXj : X j = ∅ := by rw [hB.2.2.2 x j h, hne]
  obtain ⟨hxj, hlt⟩ := h
  rcases (hB.2.1 x).1 j (Ne.symm hxj) with h1 | h1 | h1
  · linarith [I.mono x _ _ (sub_of_holds h1)]
  · have hb : U.b j x = I.graph.Eij j x := by rw [← E_sdiff_a U j x, hne, Finset.sdiff_empty]
    have : U.a x j ⊆ X x := by
      intro g hg
      have : g ∈ U.b j x := by rw [hb, Eij_comm]; exact a_sub U x j hg
      exact sub_of_holds h1 this
    linarith [I.mono x _ _ this]
  · have hun : Disjoint (U.a x j) (allocated X) := by
      apply unalloc_of hB.1 (a_sub U x j)
      · rw [Finset.disjoint_left]; intro g hga hgX
        have : g ∈ X x ∩ I.graph.Eij x j := Finset.mem_inter.2 ⟨hgX, a_sub U x j hga⟩
        rw [show X x ∩ I.graph.Eij x j = ∅ from h1] at this; simp at this
      · rw [hXj]; exact Finset.disjoint_empty_right _
    linarith [(hB.2.1 x).2 _ (isUnit_a hxj) hun]

lemma resent_unique {X : Alloc n m} (hB : IsBasic U X) {x y j : Fin n} (hx : Resents U X x j)
    (hy : Resents U X y j) : x = y := by
  by_contra hxy
  have e : U.a j x = U.a j y := by rw [← hB.2.2.2 x j hx, ← hB.2.2.2 y j hy]
  obtain ⟨g, hg⟩ := resent_nonempty hB hx
  have h1 := a_sub U j x hg
  have h2 := a_sub U j y (e ▸ hg)
  exact Finset.disjoint_left.1 (Eij_disj I.graph j hxy) h1 h2

lemma resenter_not_resented {X : Alloc n m} (hH : IsHeightOne U X) {x j : Fin n}
    (h : Resents U X x j) : ¬ IsResented U X x := by
  rintro ⟨w, hw⟩; exact hH.2 w x j hw h

lemma resented_not_resenter {X : Alloc n m} (hH : IsHeightOne U X) {x j : Fin n}
    (h : Resents U X x j) (y : Fin n) : ¬ Resents U X j y := hH.2 x j y h

variable (U)

lemma mem_Aset_of_mem {X : Alloc n m} {q j : Fin n} {g : Fin m} (hg : g ∈ I.graph.Eij q j) :
    g ∈ Aset U X q ↔
      (j ≠ q ∧ X q ∩ I.graph.Eij q j = ∅ ∧ X j ∩ I.graph.Eij q j = ∅ ∧ g ∈ U.a q j) ∨
      (j ≠ q ∧ X q ∩ I.graph.Eij q j = ∅ ∧ (X j ∩ I.graph.Eij q j).Nonempty ∧ g ∉ X j) := by
  unfold Aset
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff]
  constructor
  · rintro (⟨j', ⟨h1, h2, h3⟩, hga⟩ | ⟨j', ⟨h1, h2, h3⟩, hgE, hgX⟩)
    · have : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (Eij_disj I.graph q hne) (a_sub U q j' hga) hg
      subst this; exact Or.inl ⟨h1, h2, h3, hga⟩
    · have : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (Eij_disj I.graph q hne) hgE hg
      subst this; exact Or.inr ⟨h1, h2, h3, hgX⟩
  · rintro (⟨h1, h2, h3, hga⟩ | ⟨h1, h2, h3, hgX⟩)
    · exact Or.inl ⟨j, ⟨h1, h2, h3⟩, hga⟩
    · exact Or.inr ⟨j, ⟨h1, h2, h3⟩, hg, hgX⟩

lemma Aset_inter_empty {X : Alloc n m} {q j : Fin n} (hjq : j ≠ q)
    (hq : X q ∩ I.graph.Eij q j = ∅) (hj : X j ∩ I.graph.Eij q j = ∅) :
    Aset U X q ∩ I.graph.Eij q j = U.a q j := by
  ext g; simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hA, hg⟩
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, -, h⟩ | ⟨-, -, h, -⟩
    · exact h
    · rw [hj] at h; simp at h
  · intro ha
    have hg := a_sub U q j ha
    exact ⟨(mem_Aset_of_mem U hg).2 (Or.inl ⟨hjq, hq, hj, ha⟩), hg⟩

lemma Aset_inter_nonempty {X : Alloc n m} {q j : Fin n} (hjq : j ≠ q)
    (hq : X q ∩ I.graph.Eij q j = ∅) (hj : (X j ∩ I.graph.Eij q j).Nonempty) :
    Aset U X q ∩ I.graph.Eij q j = I.graph.Eij q j \ X j := by
  ext g; simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨hA, hg⟩
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
    · rw [h] at hj; simp at hj
    · exact ⟨hg, h⟩
  · rintro ⟨hg, hgX⟩
    exact ⟨(mem_Aset_of_mem U hg).2 (Or.inr ⟨hjq, hq, hj, hgX⟩), hg⟩

lemma Aset_inter_of_q {X : Alloc n m} {q j : Fin n} (hq : (X q ∩ I.graph.Eij q j).Nonempty) :
    Aset U X q ∩ I.graph.Eij q j = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hA hg
  rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ <;>
  · rw [h] at hq; simp at hq

lemma Aset_subset_E (X : Alloc n m) (q : Fin n) : Aset U X q ⊆ I.graph.E q := by
  intro g hg
  unfold Aset at hg
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff] at hg
  rcases hg with ⟨j, -, h⟩ | ⟨j, -, h, -⟩
  · exact Eij_subset_E I.graph q j (a_sub U q j h)
  · exact Eij_subset_E I.graph q j h

lemma Aset_unalloc {X : Alloc n m} (hO : IsOrientation I.graph X) (q : Fin n) :
    Disjoint (Aset U X q) (allocated X) := by
  rw [disj_alloc_iff]; intro l
  rw [Finset.disjoint_left]; intro g hA hgl
  have hgE := Aset_subset_E U X q hA
  rw [E_eq_biUnion, Finset.mem_biUnion] at hgE
  obtain ⟨j, -, hg⟩ := hgE
  rcases orient_mem hO hg hgl with h | h
  · subst h
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, h, -, -⟩ | ⟨-, h, -, -⟩ <;>
    · have : g ∈ X l ∩ I.graph.Eij l j := Finset.mem_inter.2 ⟨hgl, hg⟩
      rw [h] at this; simp at this
  · subst h
    rcases (mem_Aset_of_mem U hg).1 hA with ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
    · have : g ∈ X l ∩ I.graph.Eij q l := Finset.mem_inter.2 ⟨hgl, hg⟩
      rw [h] at this; simp at this
    · exact h hgl

lemma rule4_le {X' : Alloc n m}
    (hR4 : ∀ i j, i ≠ j →
      ∃ A B : Finset (Fin m), ((A = U.a i j ∧ B = U.b i j) ∨ (A = U.a j i ∧ B = U.b j i)) ∧
        ∀ l, X' l ∩ I.graph.Eij i j = ∅ ∨ X' l ∩ I.graph.Eij i j = A ∨
          X' l ∩ I.graph.Eij i j = B)
    (q j l : Fin n) : I.v q (X' l ∩ I.graph.Eij q j) ≤ I.v q (U.a q j) := by
  by_cases hqj : q = j
  · subst hqj; rw [Eij_self, Finset.inter_empty]; exact I.mono _ _ _ (Finset.empty_subset _)
  obtain ⟨A, B, hAB, hl⟩ := hR4 q j hqj
  have h := le_a_ij U q j
  rcases hl l with e | e | e <;> rw [e]
  · exact I.mono _ _ _ (Finset.empty_subset _)
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_refl _
    · exact h.1
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.2.2
    · exact h.2.1

end EFXMultigraph.S5H

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S5L61

open EFXMultigraph EFXMultigraph.S5H

variable {n m : ℕ} {I : MultigraphInstance n m} {U : UnitBundles I}

lemma unit_le_a {B : Finset (Fin m)} (hB : U.IsUnit B) {i l : Fin n}
    (hsub : B ⊆ I.graph.Eij i l) : I.v i B ≤ I.v i (U.a i l) := by
  rcases B.eq_empty_or_nonempty with he | ⟨g, hg⟩
  · rw [he]; exact v_mono I i (Finset.empty_subset _)
  obtain ⟨p, q, hpq, hBf⟩ := hB
  have hg1 : g ∈ I.graph.Eij p q := by
    rcases hBf with rfl | rfl
    · exact a_sub U p q hg
    · exact b_sub U p q hg
  have e := Eij_inter_eq I.graph hg1 (hsub hg)
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases hBf with rfl | rfl
    · exact le_refl _
    · exact U.a_ge_b p q
  · rcases hBf with rfl | rfl
    · exact (le_a_ij U q p).1
    · exact (le_a_ij U q p).2.1

lemma unit_split {X : Alloc n m} (hO : IsOrientation I.graph X) {B : Finset (Fin m)}
    (hBu : U.IsUnit B) {g : Fin m} (hg : g ∈ B) {z : Fin n} (hgz : g ∈ X z) :
    ∃ y, y ≠ z ∧ g ∈ I.graph.Eij z y ∧ B ⊆ I.graph.Eij z y := by
  obtain ⟨p, q, hpq, hBf⟩ := hBu
  have hgpq : g ∈ I.graph.Eij p q := by
    rcases hBf with rfl | rfl
    · exact a_sub U p q hg
    · exact b_sub U p q hg
  have hiE : z ∈ I.graph.ends g := (mem_E I.graph z g).1 (hO.2 z hgz)
  obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hiE
  have hgy : g ∈ I.graph.Eij z y := (mem_Eij I.graph z y g).2 hy
  have hEe : I.graph.Eij p q = I.graph.Eij z y := by
    ext g'; rw [mem_Eij, mem_Eij, Eij_inter_eq I.graph hgpq hgy]
  refine ⟨y, ?_, hgy, ?_⟩
  · intro h; rw [h, Eij_self] at hgy; simp at hgy
  · rw [← hEe]; rcases hBf with rfl | rfl
    · exact a_sub U p q
    · exact b_sub U p q

lemma zero_le {x z y : Fin n} {B S : Finset (Fin m)} (hxz : x ≠ z) (hxy : x ≠ y)
    (hB : B ⊆ I.graph.Eij z y) : I.v x B ≤ I.v x S := by
  have : I.v x B = I.v x ∅ := by
    rw [I.supported, Finset.disjoint_iff_inter_eq_empty.1
      ((E_disj_Eij I.graph hxz hxy).mono_right hB).symm]
  rw [this]; exact v_mono I x (Finset.empty_subset _)

lemma Dset_inter {X : Alloc n m} (x y : Fin n) :
    Dset U X x ∩ I.graph.Eij x y = if IsResented U X y then U.b y x else ∅ := by
  ext g
  simp only [Dset, resentedSet, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨q, hq, hg⟩, hgE⟩
    have hgq : g ∈ I.graph.Eij q x := b_sub U q x hg
    have e := Eij_inter_eq I.graph hgq hgE
    have hqy : q = y := by
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, -⟩
      · rw [h1, h2]
      · exact h1
    subst hqy
    rw [if_pos hq]; exact hg
  · intro h
    split_ifs at h with hy
    · exact ⟨⟨y, hy, h⟩, by rw [Eij_comm]; exact b_sub U y x h⟩
    · simp at h

lemma Dset_sub (X : Alloc n m) (x : Fin n) : Dset U X x ⊆ I.graph.E x := by
  intro g hg
  simp only [Dset, Finset.mem_biUnion] at hg
  obtain ⟨q, -, hg⟩ := hg
  exact Eij_subset_E' I.graph q x (b_sub U q x hg)

noncomputable def upd61 (Γ : Multigraph n m) (a : Fin n → Fin n → Finset (Fin m))
    (D : Fin n → Finset (Fin m)) (X : Alloc n m) (k i l j : Fin n) : Alloc n m :=
  fun x => if x = i then a i l ∪ D i else if x = k then a k i
    else if x = j then a j k ∪ (D j \ Γ.Eij i j) ∪ a j i else if x = l then a l j else X x

noncomputable def Y61 (U : UnitBundles I) (X : Alloc n m) (k i l j : Fin n) : Alloc n m :=
  upd61 I.graph U.a (Dset U X) X k i l j

lemma E_inter_E (Γ : Multigraph n m) {x y : Fin n} (hxy : x ≠ y) :
    Γ.E x ∩ Γ.E y ⊆ Γ.Eij x y := by
  intro g hg
  rw [Finset.mem_inter, mem_E, mem_E] at hg
  exact (mem_Eij Γ x y g).2 ((Sym2.mem_and_mem_iff hxy).1 hg)

lemma inter_empty_sub {B : Finset (Fin m)} {p q r t : Fin n} (hB : B ⊆ I.graph.Eij p q)
    (hd : Disjoint (I.graph.Eij p q) (I.graph.Eij r t)) : B ∩ I.graph.Eij r t = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.1 (hd.mono_left hB)

lemma drop_root {X Y : Alloc n m} (hH : IsHeightOne U X)
    (himp : ∀ x, I.v x (X x) ≤ I.v x (Y x)) {r p : Fin n} (hrnr : ¬ IsResented U X r)
    (hYr : Y r = U.a r p) (hkeep : ∀ y, Resents U X r y → y ≠ p → Y y = X y)
    {B : Finset (Fin m)} (hBu : U.IsUnit B) (hBd : Disjoint B (allocated Y)) {g : Fin m}
    (hgB : g ∈ B) (hgr : g ∈ X r) (x : Fin n) : I.v x B ≤ I.v x (Y x) := by
  have hO := hH.1.1
  have hU := hH.1.2.1
  have hres := hH.1.2.2.2
  obtain ⟨y, hyr, hgE, hBsub⟩ := unit_split hO hBu hgB hgr
  by_cases hxr : x = r
  · subst hxr
    by_cases hyp : y = p
    · subst hyp; rw [hYr]; exact unit_le_a hBu hBsub
    refine le_trans ?_ (himp x)
    by_cases hR : Resents U X x y
    · have hYy := hkeep y hR hyp
      have hXy := hres x y hR
      have hBb : B ⊆ U.b y x := by
        intro g' hg'
        have h1 : g' ∈ I.graph.Eij y x := by rw [Eij_comm]; exact hBsub hg'
        have h2 : g' ∉ U.a y x := by
          intro h
          have : g' ∈ Y y := by rw [hYy, hXy]; exact h
          exact Finset.disjoint_left.1 (disj_alloc_iff.1 hBd y) hg' this
        rw [← E_sdiff_a]; exact Finset.mem_sdiff.2 ⟨h1, h2⟩
      rcases (hU x).1 y hyr with h | h | h <;> dsimp only [Holds] at h
      · exfalso
        have : I.v x (U.a x y) ≤ I.v x (X x) := by
          rw [← h]; exact v_mono I x Finset.inter_subset_left
        linarith [hR.2]
      · exact v_mono I x (hBb.trans (by rw [← h]; exact Finset.inter_subset_left))
      · exfalso
        have : g ∈ X x ∩ I.graph.Eij x y := Finset.mem_inter.2 ⟨hgr, hgE⟩
        rw [h] at this; simp at this
    · have : I.v x (U.a x y) ≤ I.v x (X x) := by
        by_contra hc; exact hR ⟨Ne.symm hyr, lt_of_not_ge hc⟩
      exact le_trans (unit_le_a hBu hBsub) this
  by_cases hxy : x = y
  · subst hxy
    refine le_trans ?_ (himp x)
    have h1 : I.v x B ≤ I.v x (U.a x r) := unit_le_a hBu (by rw [Eij_comm]; exact hBsub)
    have h2 : I.v x (U.a x r) ≤ I.v x (X x) := by
      by_contra hc; exact hrnr ⟨x, hyr, lt_of_not_ge hc⟩
    exact le_trans h1 h2
  · exact zero_le hxr hxy hBsub

lemma drop_child {X Y : Alloc n m} (hO : IsOrientation I.graph X)
    (himp : ∀ x, I.v x (X x) ≤ I.v x (Y x)) {c p : Fin n} (hXc : X c = U.a c p)
    (hYp : Y p = U.a p c) {B : Finset (Fin m)} (hBu : U.IsUnit B) {g : Fin m}
    (hgB : g ∈ B) (hgc : g ∈ X c) (x : Fin n) : I.v x B ≤ I.v x (Y x) := by
  obtain ⟨y, hyc, hgE, hBsub⟩ := unit_split hO hBu hgB hgc
  have hgp : g ∈ I.graph.Eij c p := by rw [hXc] at hgc; exact a_sub U c p hgc
  have hyp : y = p := by
    by_contra h
    exact Finset.disjoint_left.1 (Eij_disj I.graph c h) hgE hgp
  subst hyp
  by_cases hxc : x = c
  · subst hxc
    refine le_trans ?_ (himp x)
    rw [hXc]; exact unit_le_a hBu hBsub
  by_cases hxy : x = y
  · subst hxy; rw [hYp]; exact unit_le_a hBu (by rw [Eij_comm]; exact hBsub)
  · exact zero_le hxc hxy hBsub

def Pre61 (U : UnitBundles I) (X : Alloc n m) (k i l j : Fin n) : Prop :=
  IsHeightOne U X ∧ [k, i, l, j].Nodup ∧ Resents U X k i ∧ Resents U X l j ∧
    I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧ I.v i (X i) < I.v i (Dset U X i ∪ U.a i l)

section

variable {X : Alloc n m} {k i l j : Fin n} (hP : Pre61 U X k i l j)
include hP

lemma nd : k ≠ i ∧ k ≠ l ∧ k ≠ j ∧ i ≠ l ∧ i ≠ j ∧ l ≠ j := by
  have h := hP.2.1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2, h.2.1.1, h.2.1.2, h.2.2.1⟩

lemma Y_i : Y61 U X k i l j i = U.a i l ∪ Dset U X i := by
  simp [Y61, upd61]

lemma Y_k : Y61 U X k i l j k = U.a k i := by
  obtain ⟨h1, -⟩ := nd hP
  simp [Y61, upd61, h1]

lemma Y_j : Y61 U X k i l j j =
    U.a j k ∪ (Dset U X j \ I.graph.Eij i j) ∪ U.a j i := by
  obtain ⟨-, -, h3, -, h5, -⟩ := nd hP
  simp [Y61, upd61, Ne.symm h3, Ne.symm h5]

lemma Y_l : Y61 U X k i l j l = U.a l j := by
  obtain ⟨-, h2, -, h4, -, h6⟩ := nd hP
  simp [Y61, upd61, Ne.symm h2, Ne.symm h4, h6]

lemma Y_o {x : Fin n} (hi : x ≠ i) (hk : x ≠ k) (hj : x ≠ j) (hl : x ≠ l) :
    Y61 U X k i l j x = X x := by
  simp [Y61, upd61, hi, hk, hj, hl]

lemma k_nres : ¬ IsResented U X k := resenter_not_resented hP.1 hP.2.2.1
lemma l_nres : ¬ IsResented U X l := resenter_not_resented hP.1 hP.2.2.2.1
lemma i_res : IsResented U X i := ⟨k, hP.2.2.1⟩
lemma j_res : IsResented U X j := ⟨l, hP.2.2.2.1⟩
lemma X_i : X i = U.a i k := hP.1.1.2.2.2 k i hP.2.2.1
lemma X_j : X j = U.a j l := hP.1.1.2.2.2 l j hP.2.2.2.1

lemma Dji : Dset U X j ∩ I.graph.Eij j i = U.b i j := by
  rw [Dset_inter, if_pos (i_res hP)]

lemma imp_j (hI : I.Cancelable) :
    I.v j (X j) < I.v j (Y61 U X k i l j j) := by
  obtain ⟨hk', -⟩ := nd hP
  have hj' := hP.2.2.2.2.1
  have hD := Dji hP
  set R := U.a j k ∪ (Dset U X j \ I.graph.Eij i j) with hR
  have e1 : Dset U X j ∪ U.a j k = U.b i j ∪ R := by
    ext g
    simp only [Finset.mem_union, Finset.mem_sdiff, hR]
    constructor
    · rintro (h | h)
      · by_cases hg : g ∈ I.graph.Eij i j
        · left; rw [← hD]; exact Finset.mem_inter.2 ⟨h, by rw [Eij_comm]; exact hg⟩
        · right; right; exact ⟨h, hg⟩
      · right; left; exact h
    · rintro (h | h | h)
      · left; rw [← hD] at h; exact (Finset.mem_inter.1 h).1
      · right; exact h
      · left; exact h.1
  have e2 : Y61 U X k i l j j = U.a j i ∪ R := by
    rw [Y_j hP, hR, Finset.union_comm]
  rw [e2]
  refine lt_of_lt_of_le hj' ?_
  rw [e1]
  apply cancel_union (hI j) R
  · rw [hR, Finset.disjoint_union_left]
    have hE : Disjoint (U.a j k) (I.graph.Eij j i) :=
      (Eij_disj I.graph j hk').mono_left (a_sub U j k)
    have hE2 : Disjoint (Dset U X j \ I.graph.Eij i j) (I.graph.Eij j i) := by
      rw [Eij_comm]; exact Finset.sdiff_disjoint
    have hs : U.b i j ∪ U.a j i ⊆ I.graph.Eij j i :=
      Finset.union_subset (by rw [Eij_comm]; exact b_sub U i j) (a_sub U j i)
    exact ⟨hE.mono_right hs, hE2.mono_right hs⟩
  · exact (le_a_ij U j i).2.1

lemma imp_i : I.v i (X i) < I.v i (Y61 U X k i l j i) := by
  rw [Y_i hP, Finset.union_comm]; exact hP.2.2.2.2.2

lemma imp_k : I.v k (X k) < I.v k (Y61 U X k i l j k) := by
  rw [Y_k hP]; exact hP.2.2.1.2

lemma imp_l : I.v l (X l) < I.v l (Y61 U X k i l j l) := by
  rw [Y_l hP]; exact hP.2.2.2.1.2

lemma imp_all (hI : I.Cancelable) (x : Fin n) : I.v x (X x) ≤ I.v x (Y61 U X k i l j x) := by
  by_cases hi : x = i
  · rw [hi]; exact (imp_i hP).le
  by_cases hk : x = k
  · rw [hk]; exact (imp_k hP).le
  by_cases hj : x = j
  · rw [hj]; exact (imp_j hP hI).le
  by_cases hl : x = l
  · rw [hl]; exact (imp_l hP).le
  rw [Y_o hP hi hk hj hl]

lemma res_sub (hI : I.Cancelable) {x y : Fin n} (h : Resents U (Y61 U X k i l j) x y) :
    Resents U X x y := ⟨h.1, lt_of_le_of_lt (imp_all hP hI x) h.2⟩

lemma nres_k (hI : I.Cancelable) : ¬ IsResented U (Y61 U X k i l j) k := by
  rintro ⟨w, hw⟩; exact hP.1.2 w k i (res_sub hP hI hw) hP.2.2.1

lemma nres_l (hI : I.Cancelable) : ¬ IsResented U (Y61 U X k i l j) l := by
  rintro ⟨w, hw⟩; exact hP.1.2 w l j (res_sub hP hI hw) hP.2.2.2.1

lemma nres_i (hI : I.Cancelable) : ¬ IsResented U (Y61 U X k i l j) i := by
  rintro ⟨w, hw⟩
  have := resent_unique hP.1.1 (res_sub hP hI hw) hP.2.2.1
  rw [this] at hw
  have h2 := hw.2
  rw [Y_k hP] at h2; exact lt_irrefl _ h2

lemma nres_j (hI : I.Cancelable) : ¬ IsResented U (Y61 U X k i l j) j := by
  rintro ⟨w, hw⟩
  have := resent_unique hP.1.1 (res_sub hP hI hw) hP.2.2.2.1
  rw [this] at hw
  have h2 := hw.2
  rw [Y_l hP] at h2; exact lt_irrefl _ h2

lemma Yk_inter (y : Fin n) :
    Y61 U X k i l j k ∩ I.graph.Eij k y = if y = i then U.a k i else ∅ := by
  rw [Y_k hP]
  split_ifs with h
  · subst h; exact Finset.inter_eq_left.2 (a_sub U k y)
  · exact inter_empty_sub (a_sub U k i) (Eij_disj I.graph k (Ne.symm h))

lemma Yl_inter (y : Fin n) :
    Y61 U X k i l j l ∩ I.graph.Eij l y = if y = j then U.a l j else ∅ := by
  rw [Y_l hP]
  split_ifs with h
  · subst h; exact Finset.inter_eq_left.2 (a_sub U l y)
  · exact inter_empty_sub (a_sub U l j) (Eij_disj I.graph l (Ne.symm h))

lemma Yi_inter_l : Y61 U X k i l j i ∩ I.graph.Eij i l = U.a i l := by
  rw [Y_i hP, Finset.union_inter_distrib_right, Finset.inter_eq_left.2 (a_sub U i l), Dset_inter,
    if_neg (l_nres hP), Finset.union_empty]

lemma Yi_inter (y : Fin n) (hy : y ≠ l) :
    Y61 U X k i l j i ∩ I.graph.Eij i y = if IsResented U X y then U.b y i else ∅ := by
  rw [Y_i hP, Finset.union_inter_distrib_right,
    inter_empty_sub (a_sub U i l) (Eij_disj I.graph i (Ne.symm hy)), Finset.empty_union,
    Dset_inter]

lemma Yj_inter_k : Y61 U X k i l j j ∩ I.graph.Eij j k = U.a j k := by
  obtain ⟨hki, -⟩ := nd hP
  rw [Y_j hP, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.2 (a_sub U j k),
    inter_empty_sub (a_sub U j i) (Eij_disj I.graph j (Ne.symm hki))]
  have : (Dset U X j \ I.graph.Eij i j) ∩ I.graph.Eij j k = ∅ := by
    apply Finset.subset_empty.1
    refine (Finset.inter_subset_inter_right Finset.sdiff_subset).trans ?_
    rw [Dset_inter, if_neg (k_nres hP)]
  rw [this]; simp

lemma Yj_inter_i : Y61 U X k i l j j ∩ I.graph.Eij j i = U.a j i := by
  obtain ⟨hki, -⟩ := nd hP
  rw [Y_j hP, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
    Finset.inter_eq_left.2 (a_sub U j i),
    inter_empty_sub (a_sub U j k) (Eij_disj I.graph j hki)]
  have : (Dset U X j \ I.graph.Eij i j) ∩ I.graph.Eij j i = ∅ := by
    rw [Eij_comm I.graph j i]
    exact Finset.disjoint_iff_inter_eq_empty.1 Finset.sdiff_disjoint
  rw [this]; simp

lemma Yj_inter (y : Fin n) (hyk : y ≠ k) (hyi : y ≠ i) :
    Y61 U X k i l j j ∩ I.graph.Eij j y = if IsResented U X y then U.b y j else ∅ := by
  rw [Y_j hP, Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
    inter_empty_sub (a_sub U j i) (Eij_disj I.graph j (Ne.symm hyi)),
    inter_empty_sub (a_sub U j k) (Eij_disj I.graph j (Ne.symm hyk)), Finset.empty_union,
    Finset.union_empty, ← Dset_inter]
  ext g
  simp only [Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, fun h3 => ?_⟩, h2⟩
    rw [Eij_comm] at h3
    exact Finset.disjoint_left.1 (Eij_disj I.graph j hyi.symm) h3 h2

lemma Y_sub_E (x : Fin n) : Y61 U X k i l j x ⊆ I.graph.E x := by
  have hO := hP.1.1.1
  by_cases hi : x = i
  · rw [hi, Y_i hP]
    exact Finset.union_subset ((a_sub U i l).trans (Eij_subset_E I.graph i l)) (Dset_sub X i)
  by_cases hk : x = k
  · rw [hk, Y_k hP]; exact (a_sub U k i).trans (Eij_subset_E I.graph k i)
  by_cases hj : x = j
  · rw [hj, Y_j hP]
    exact Finset.union_subset (Finset.union_subset ((a_sub U j k).trans (Eij_subset_E I.graph j k))
      (Finset.sdiff_subset.trans (Dset_sub X j))) ((a_sub U j i).trans (Eij_subset_E I.graph j i))
  by_cases hl : x = l
  · rw [hl, Y_l hP]; exact (a_sub U l j).trans (Eij_subset_E I.graph l j)
  rw [Y_o hP hi hk hj hl]; exact hO.2 x

lemma disjE {x y : Fin n} (hxy : x ≠ y) {A B : Finset (Fin m)}
    (hx : Y61 U X k i l j x ∩ I.graph.Eij x y = A) (hy : Y61 U X k i l j y ∩ I.graph.Eij x y = B)
    (hAB : Disjoint A B) : Disjoint (Y61 U X k i l j x) (Y61 U X k i l j y) := by
  rw [Finset.disjoint_left]
  intro g gx gy
  have gE : g ∈ I.graph.Eij x y :=
    E_inter_E I.graph hxy (Finset.mem_inter.2 ⟨Y_sub_E hP x gx, Y_sub_E hP y gy⟩)
  have h1 : g ∈ A := by rw [← hx]; exact Finset.mem_inter.2 ⟨gx, gE⟩
  have h2 : g ∈ B := by rw [← hy]; exact Finset.mem_inter.2 ⟨gy, gE⟩
  exact Finset.disjoint_left.1 hAB h1 h2

lemma b_disj_X (y z : Fin n) (hy : IsResented U X y) : Disjoint (U.b y z) (X y) := by
  obtain ⟨w, hw⟩ := hy
  rw [hP.1.1.2.2.2 w y hw]
  by_cases hwz : w = z
  · rw [hwz]; exact (U.disjoint y z).symm
  · exact ((Eij_disj I.graph y (Ne.symm hwz)).mono_left (b_sub U y z)).mono_right (a_sub U y w)

lemma D_k (y : Fin n) (hy : y ≠ k) :
    Disjoint (Y61 U X k i l j k) (Y61 U X k i l j y) := by
  obtain ⟨hki, hkl, -⟩ := nd hP
  by_cases hyi : y = i
  · subst hyi
    refine disjE hP (Ne.symm hy) (Yk_inter hP y) (B := ∅) ?_ (Finset.disjoint_empty_right _)
    rw [Eij_comm, Yi_inter hP k hkl, if_neg (k_nres hP)]
  · exact disjE hP (Ne.symm hy) (Yk_inter hP y) rfl (by rw [if_neg hyi]; exact Finset.disjoint_empty_left _)

lemma D_l (y : Fin n) (hy : y ≠ l) :
    Disjoint (Y61 U X k i l j l) (Y61 U X k i l j y) := by
  obtain ⟨-, hkl, -, -, -, hlj⟩ := nd hP
  by_cases hyj : y = j
  · subst hyj
    refine disjE hP (Ne.symm hy) (Yl_inter hP y) (B := ∅) ?_ (Finset.disjoint_empty_right _)
    rw [Eij_comm, Yj_inter hP l (Ne.symm hkl) (by obtain ⟨-, -, -, h, -⟩ := nd hP; exact Ne.symm h),
      if_neg (l_nres hP)]
  · exact disjE hP (Ne.symm hy) (Yl_inter hP y) rfl (by rw [if_neg hyj]; exact Finset.disjoint_empty_left _)

lemma D_ij : Disjoint (Y61 U X k i l j i) (Y61 U X k i l j j) := by
  obtain ⟨-, -, -, -, hij, hlj⟩ := nd hP
  exact disjE hP hij (Yi_inter hP j (Ne.symm hlj)) (B := U.a j i)
    (by rw [Eij_comm]; exact Yj_inter_i hP) (by rw [if_pos (j_res hP)]; exact (U.disjoint j i).symm)

lemma D_io (y : Fin n) (hi : y ≠ i) (hk : y ≠ k) (hj : y ≠ j) (hl : y ≠ l) :
    Disjoint (Y61 U X k i l j i) (Y61 U X k i l j y) := by
  refine disjE hP (Ne.symm hi) (Yi_inter hP y hl) rfl ?_
  rw [Y_o hP hi hk hj hl]
  split_ifs with hy
  · exact (b_disj_X hP y i hy).mono_right Finset.inter_subset_left
  · exact Finset.disjoint_empty_left _

lemma D_jo (y : Fin n) (hi : y ≠ i) (hk : y ≠ k) (hj : y ≠ j) (hl : y ≠ l) :
    Disjoint (Y61 U X k i l j j) (Y61 U X k i l j y) := by
  refine disjE hP (Ne.symm hj) (Yj_inter hP y hk hi) rfl ?_
  rw [Y_o hP hi hk hj hl]
  split_ifs with hy
  · exact (b_disj_X hP y j hy).mono_right Finset.inter_subset_left
  · exact Finset.disjoint_empty_left _

lemma Y_orient : IsOrientation I.graph (Y61 U X k i l j) := by
  have hO := hP.1.1.1
  refine ⟨fun x y hxy => show Disjoint (Y61 U X k i l j x) (Y61 U X k i l j y) from ?_, Y_sub_E hP⟩
  by_cases hxk : x = k
  · subst hxk; exact D_k hP y (Ne.symm hxy)
  by_cases hyk : y = k
  · subst hyk; exact (D_k hP x hxy).symm
  by_cases hxl : x = l
  · subst hxl; exact D_l hP y (Ne.symm hxy)
  by_cases hyl : y = l
  · subst hyl; exact (D_l hP x hxy).symm
  by_cases hxi : x = i
  · subst hxi
    by_cases hyj : y = j
    · subst hyj; exact D_ij hP
    · exact D_io hP y (Ne.symm hxy) hyk hyj hyl
  by_cases hyi : y = i
  · subst hyi
    by_cases hxj : x = j
    · subst hxj; exact (D_ij hP).symm
    · exact (D_io hP x hxy hxk hxj hxl).symm
  by_cases hxj : x = j
  · subst hxj; exact D_jo hP y hyi hyk (Ne.symm hxy) hyl
  by_cases hyj : y = j
  · subst hyj; exact (D_jo hP x hxi hxk hxy hxl).symm
  rw [Y_o hP hxi hxk hxj hxl, Y_o hP hyi hyk hyj hyl]; exact hO.1 hxy

lemma Y_unit1 (x : Fin n) : ∀ y, y ≠ x →
    Holds I.graph (Y61 U X k i l j) x y (U.a x y) ∨ Holds I.graph (Y61 U X k i l j) x y (U.b y x) ∨
      Holds I.graph (Y61 U X k i l j) x y ∅ := by
  intro y hyx
  unfold Holds
  by_cases hxk : x = k
  · subst hxk; rw [Yk_inter hP y]
    split_ifs with h
    · subst h; exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  by_cases hxl : x = l
  · subst hxl; rw [Yl_inter hP y]
    split_ifs with h
    · subst h; exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  by_cases hxi : x = i
  · subst hxi
    by_cases hyl : y = l
    · subst hyl; exact Or.inl (Yi_inter_l hP)
    rw [Yi_inter hP y hyl]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  by_cases hxj : x = j
  · subst hxj
    by_cases hyk : y = k
    · subst hyk; exact Or.inl (Yj_inter_k hP)
    by_cases hyi : y = i
    · subst hyi; exact Or.inl (Yj_inter_i hP)
    rw [Yj_inter hP y hyk hyi]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rw [Y_o hP hxi hxk hxj hxl]; exact (hP.1.1.2.1 x).1 y hyx

lemma Y_unit2 (hI : I.Cancelable) (x : Fin n) (B : Finset (Fin m)) (hBu : U.IsUnit B)
    (hBd : Disjoint B (allocated (Y61 U X k i l j))) : I.v x B ≤ I.v x (Y61 U X k i l j x) := by
  have hO := hP.1.1.1
  have hU := hP.1.1.2.1
  have himp := imp_all hP hI
  obtain ⟨hki, hkl, hkj, hil, hij, hlj⟩ := nd hP
  by_cases hBX : Disjoint B (allocated X)
  · exact le_trans ((hU x).2 B hBu hBX) (himp x)
  rw [Finset.not_disjoint_iff] at hBX
  obtain ⟨g, hgB, hgX⟩ := hBX
  obtain ⟨z, -, hgz⟩ := Finset.mem_biUnion.1 hgX
  have hgY : ∀ y, g ∉ Y61 U X k i l j y := fun y hy =>
    Finset.disjoint_left.1 (disj_alloc_iff.1 hBd y) hgB hy
  by_cases hzi : z = i
  · subst hzi; exact drop_child hO himp (X_i hP) (Y_k hP) hBu hgB hgz x
  by_cases hzj : z = j
  · subst hzj; exact drop_child hO himp (X_j hP) (Y_l hP) hBu hgB hgz x
  by_cases hzk : z = k
  · subst hzk
    refine drop_root hP.1 himp (k_nres hP) (Y_k hP) (fun y hy hyi => ?_) hBu hBd hgB hgz x
    have hyj : y ≠ j := fun h => hkl (resent_unique hP.1.1 (h ▸ hy) hP.2.2.2.1)
    have hyl : y ≠ l := fun h => l_nres hP ⟨z, h ▸ hy⟩
    exact Y_o hP hyi hy.1.symm hyj hyl
  by_cases hzl : z = l
  · subst hzl
    refine drop_root hP.1 himp (l_nres hP) (Y_l hP) (fun y hy hyj => ?_) hBu hBd hgB hgz x
    have hyi : y ≠ i := fun h => hkl (resent_unique hP.1.1 hP.2.2.1 (h ▸ hy))
    have hyk : y ≠ k := fun h => k_nres hP ⟨z, h ▸ hy⟩
    exact Y_o hP hyi hyk hyj hy.1.symm
  exact absurd (by rw [Y_o hP hzi hzk hzj hzl]; exact hgz) (hgY z)

lemma Y_heightOne (hI : I.Cancelable) : IsHeightOne U (Y61 U X k i l j) := by
  have hF := hP.1.1.2.2.1
  have hres := hP.1.1.2.2.2
  have hh := hP.1.2
  refine ⟨⟨Y_orient hP, fun x => ⟨Y_unit1 hP x, Y_unit2 hP hI x⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine hF.1.anti ?_
    intro a b hab
    rw [SimpleGraph.fromRel_adj] at hab ⊢
    exact ⟨hab.1, hab.2.imp (res_sub hP hI) (res_sub hP hI)⟩
  · intro u w h1 h2; exact hF.2 u w (res_sub hP hI h1) (res_sub hP hI h2)
  · intro x y h
    have hyi : y ≠ i := fun e => nres_i hP hI ⟨x, e ▸ h⟩
    have hyk : y ≠ k := fun e => nres_k hP hI ⟨x, e ▸ h⟩
    have hyj : y ≠ j := fun e => nres_j hP hI ⟨x, e ▸ h⟩
    have hyl : y ≠ l := fun e => nres_l hP hI ⟨x, e ▸ h⟩
    rw [Y_o hP hyi hyk hyj hyl]; exact hres x y (res_sub hP hI h)
  · intro u w z h1 h2; exact hh u w z (res_sub hP hI h1) (res_sub hP hI h2)

theorem Y_P57 (hI : I.Cancelable) :
    IsHeightOne U (Y61 U X k i l j) ∧ ∃ s₁ t₁ s₂ t₂ : Fin n,
      IsSupportPair U (Y61 U X k i l j) s₁ t₁ ∧ IsSupportPair U (Y61 U X k i l j) s₂ t₂ ∧
        s₁ ≠ s₂ ∧ s₁ ≠ t₂ ∧ t₁ ≠ s₂ ∧ t₁ ≠ t₂ := by
  obtain ⟨hki, hkl, hkj, hil, hij, hlj⟩ := nd hP
  exact ⟨Y_heightOne hP hI, k, i, l, j,
    ⟨hki, nres_k hP hI, nres_i hP hI, Or.inl (Y_k hP)⟩,
    ⟨hlj, nres_l hP hI, nres_j hP hI, Or.inl (Y_l hP)⟩, hkl, hkj, hil, hij⟩

end

def qList61 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    List (Fin n × Finset (Fin m)) :=
  (List.finRange n).map (fun p => (p, X p)) ++
    (List.finRange n).flatMap (fun p => (List.finRange n).map (fun q => (p, a p q)))

lemma qList61_length (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) :
    (qList61 a X).length = n + n * n := by
  simp [qList61, List.length_flatMap, List.sum_replicate]

def Rw61 (a : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (w : Fin n → Finset (Fin m) → ℝ)
    (p q : Fin n) : Prop :=
  p ≠ q ∧ w p (X p) < w p (a p q)

noncomputable def DsetW (b : Fin n → Fin n → Finset (Fin m)) (R : Fin n → Fin n → Prop)
    (x : Fin n) : Finset (Fin m) :=
  (Finset.univ.filter (fun q => ∃ y, R y q)).biUnion (fun q => b q x)

lemma Rw61_eq (X : Alloc n m) :
    Rw61 U.a X (OracleProg.restrictTo (qList61 U.a X) I.v) = Resents U X := by
  funext p q
  have e1 : OracleProg.restrictTo (qList61 U.a X) I.v p (X p) = I.v p (X p) :=
    OracleProg.restrictTo_of_mem (by simp [qList61])
  have e2 : OracleProg.restrictTo (qList61 U.a X) I.v p (U.a p q) = I.v p (U.a p q) :=
    OracleProg.restrictTo_of_mem (by simp [qList61])
  simp only [Rw61, Resents, e1, e2]

lemma DsetW_eq (X : Alloc n m) : DsetW U.b (Resents U X) = Dset U X := by
  funext x
  unfold DsetW Dset resentedSet
  congr 1
  ext q
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

theorem alg4 : PolyTimeEFXFrom4 (fun n m I U X k i l j => Pre61 (I := I) U X k i l j) := by
  obtain ⟨A, p, hA⟩ := EFXMultigraph.lemma_5_7
  refine ⟨fun n m Γ a b X k i l j => OracleProg.bind (OracleProg.ask (qList61 a X))
      (fun w => A n m Γ a b (upd61 Γ a (DsetW b (Rw61 a X w)) X k i l j)),
    Polynomial.X + Polynomial.X ^ 2 + p, fun n m I U X k i l j hI hP => ?_⟩
  have hY : upd61 I.graph U.a (DsetW U.b (Rw61 U.a X (OracleProg.restrictTo (qList61 U.a X) I.v)))
      X k i l j = Y61 U X k i l j := by
    rw [Rw61_eq, DsetW_eq]; rfl
  obtain ⟨h1, h2⟩ := hA n m I U (Y61 U X k i l j) hI (Y_P57 hP hI)
  simp only [OracleProg.eval_bind, OracleProg.queries_bind, OracleProg.eval_ask,
    OracleProg.queries_ask, hY]
  refine ⟨h1, ?_⟩
  rw [qList61_length]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow]
  have : n * n ≤ (n + m) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem lemma61 :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U X k i ∧ Resents U X l j ∧
        I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧ I.v i (X i) < I.v i (Dset U X i ∪ U.a i l) :=
  PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists alg4)
    (fun _ _ _ _ _ _ h => by
      obtain ⟨hH, k, i, l, j, h1, h2, h3, h4, h5⟩ := h
      exact ⟨k, i, l, j, hH, h1, h2, h3, h4, h5⟩)

end EFXMultigraph.S5L61

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      IsHeightOne U X ∧ ∃ k i l j : Fin n, [k, i, l, j].Nodup ∧ Resents U X k i ∧ Resents U X l j ∧
        I.v j (X j) < I.v j (Dset U X j ∪ U.a j k) ∧ I.v i (X i) < I.v i (Dset U X i ∪ U.a i l) :=
  EFXMultigraph.S5L61.lemma61
