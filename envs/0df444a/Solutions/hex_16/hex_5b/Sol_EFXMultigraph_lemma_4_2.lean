-- Prove2me | solution 1 for EFXMultigraph.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:01:45.263508+00:00
-- url     : https://prove2.me/submissions/67a86530-67a9-470f-ba8a-4bf073940b9a

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph.S2

variable {n m : ℕ}

lemma Eij_comm (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp [Multigraph.Eij, Sym2.eq_swap]

lemma Eij_self (Γ : Multigraph n m) (i : Fin n) : Γ.Eij i i = ∅ := by
  ext g
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  intro h
  exact Γ.loopless g (h ▸ Sym2.mk_isDiag_iff.2 rfl)

lemma Eij_sub_E (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j ⊆ Γ.E i := by
  intro g hg
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [hg]; exact Sym2.mem_mk_left i j

lemma mem_Eij_of_mem_E (Γ : Multigraph n m) {i j : Fin n} {g : Fin m} (hij : i ≠ j)
    (hi : g ∈ Γ.E i) (hj : g ∈ Γ.E j) : g ∈ Γ.Eij i j := by
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
  exact (Sym2.mem_and_mem_iff hij).1 ⟨hi, hj⟩

lemma Eij_disj (Γ : Multigraph n m) (i : Fin n) {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (Γ.Eij i j) (Γ.Eij i k) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact hjk (Sym2.congr_right.1 (h1.symm.trans h2))

lemma Eij_inter_E_of_ne (Γ : Multigraph n m) {i j k : Fin n} (hk : k ≠ i) (hk' : k ≠ j) :
    Disjoint (Γ.Eij i j) (Γ.E k) := by
  rw [Finset.disjoint_left]
  intro g h1 h2
  simp only [Multigraph.Eij, Multigraph.E, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  rw [h1] at h2
  rcases Sym2.mem_iff.1 h2 with h | h
  · exact hk h
  · exact hk' h

variable {I : MultigraphInstance n m}

lemma a_sub (U : UnitBundles I) (i j : Fin n) : U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub (U : UnitBundles I) (i j : Fin n) : U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma a_sub' (U : UnitBundles I) (i j : Fin n) : U.a i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact a_sub U i j

lemma b_sub' (U : UnitBundles I) (i j : Fin n) : U.b i j ⊆ I.graph.Eij j i := by
  rw [Eij_comm]; exact b_sub U i j

lemma mono (I : MultigraphInstance n m) (i : Fin n) {S T : Finset (Fin m)} (h : S ⊆ T) :
    I.v i S ≤ I.v i T := I.mono i S T h

lemma v_of_disj (I : MultigraphInstance n m) (i : Fin n) {S : Finset (Fin m)} (T : Finset (Fin m))
    (h : Disjoint S (I.graph.E i)) : I.v i S ≤ I.v i T := by
  rw [I.supported i S, Finset.disjoint_iff_inter_eq_empty.1 h]
  exact mono I i (Finset.empty_subset _)

/-- For agent `i`, `a_{i,j}` is the most valuable of the four unit bundles of `E_{i,j}`. -/
lemma le_aij (U : UnitBundles I) (i j : Fin n) :
    I.v i (U.a j i) ≤ I.v i (U.a i j) ∧ I.v i (U.b j i) ≤ I.v i (U.a i j) ∧
    I.v i (U.b i j) ≤ I.v i (U.a i j) := by
  have h := U.balanced i j
  have h2 := U.a_ge_b i j
  refine ⟨le_trans (le_max_left _ _) h.1, le_trans (le_max_right _ _) h.1, h2⟩

lemma bij_le (U : UnitBundles I) (i j : Fin n) :
    I.v i (U.b i j) ≤ I.v i (U.a j i) ∧ I.v i (U.b i j) ≤ I.v i (U.b j i) := by
  have h := (U.balanced i j).2
  exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩

lemma a_self (U : UnitBundles I) (i : Fin n) : U.a i i = ∅ :=
  Finset.subset_empty.1 (Eij_self I.graph i ▸ a_sub U i i)

lemma b_self (U : UnitBundles I) (i : Fin n) : U.b i i = ∅ :=
  Finset.subset_empty.1 (Eij_self I.graph i ▸ b_sub U i i)

/-- In an orientation, the allocated goods of `E_{i,j}` are those held by `i` or `j`. -/
lemma alloc_Eij {X : Alloc n m} (hO : ∀ k, X k ⊆ I.graph.E k) {i j : Fin n} {g : Fin m}
    (hg : g ∈ I.graph.Eij i j) (ha : g ∈ allocated X) : g ∈ X i ∨ g ∈ X j := by
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
  obtain ⟨k, hk⟩ := ha
  by_cases hki : k = i
  · subst hki; exact Or.inl hk
  by_cases hkj : k = j
  · subst hkj; exact Or.inr hk
  exact absurd (hO k hk) (Finset.disjoint_left.1 (Eij_inter_E_of_ne I.graph hki hkj) hg)

lemma mem_allocated {X : Alloc n m} {i : Fin n} {g : Fin m} (h : g ∈ X i) : g ∈ allocated X := by
  simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨i, h⟩

lemma holds_cases {U : UnitBundles I} {X : Alloc n m} (hU : IsUnitary U X) (i j : Fin n)
    (hij : j ≠ i) :
    X i ∩ I.graph.Eij i j = U.a i j ∨ X i ∩ I.graph.Eij i j = U.b j i ∨
      X i ∩ I.graph.Eij i j = ∅ := (hU i).1 j hij

/-- Lemma 2.5. -/
lemma lemma25 (U : UnitBundles I) (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X)
    (i j : Fin n) : I.v j (U.b i j) ≤ I.v j (X j) ∧ I.v j (U.b j i) ≤ I.v j (X j) := by
  obtain ⟨⟨_, hO⟩, hU⟩ := hX
  have h2 : I.v j (U.b j i) ≤ I.v j (U.b i j) := (bij_le U j i).2
  suffices h1 : I.v j (U.b i j) ≤ I.v j (X j) from ⟨h1, le_trans h2 h1⟩
  by_cases hij : i = j
  · subst hij; rw [b_self]; exact mono I _ (Finset.empty_subset _)
  have hbal : I.v j (U.b i j) ≤ I.v j (U.a j i) := (le_aij U j i).2.1
  rcases holds_cases hU j i hij with h | h | h
  · -- X_j ∩ E_{j,i} = a_{j,i}
    calc I.v j (U.b i j) ≤ I.v j (U.a j i) := hbal
      _ ≤ I.v j (X j) := mono I j (h ▸ Finset.inter_subset_left)
  · exact mono I j (h ▸ Finset.inter_subset_left)
  · -- j holds nothing of E_{i,j}
    have hXjE : ∀ g ∈ I.graph.Eij i j, g ∈ allocated X → g ∈ X i := by
      intro g hg ha
      rcases alloc_Eij hO hg ha with h' | h'
      · exact h'
      · have : g ∈ X j ∩ I.graph.Eij j i := Finset.mem_inter.2 ⟨h', (Eij_comm _ _ _) ▸ hg⟩
        rw [h] at this; simp at this
    have hunit : ∀ B, U.IsUnit B → Disjoint B (allocated X) → I.v j B ≤ I.v j (X j) := (hU j).2
    rcases holds_cases hU i j (Ne.symm hij) with h' | h' | h'
    · -- i holds a_{i,j}: b_{i,j} is unallocated
      apply hunit _ ⟨i, j, hij, Or.inr rfl⟩
      rw [Finset.disjoint_left]
      intro g hgb ha
      have hgi := hXjE g (b_sub U i j hgb) ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, b_sub U i j hgb⟩
      rw [h'] at this
      exact Finset.disjoint_left.1 (U.disjoint i j) this hgb
    · -- i holds b_{j,i}: a_{j,i} is unallocated
      refine le_trans hbal (hunit _ ⟨j, i, Ne.symm hij, Or.inl rfl⟩ ?_)
      rw [Finset.disjoint_left]
      intro g hga ha
      have hgE : g ∈ I.graph.Eij i j := Eij_comm I.graph j i ▸ a_sub U j i hga
      have hgi := hXjE g hgE ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, hgE⟩
      rw [h'] at this
      exact Finset.disjoint_left.1 (U.disjoint j i) hga this
    · -- E_{i,j} completely unallocated
      apply hunit _ ⟨i, j, hij, Or.inr rfl⟩
      rw [Finset.disjoint_left]
      intro g hgb ha
      have hgi := hXjE g (b_sub U i j hgb) ha
      have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨hgi, b_sub U i j hgb⟩
      rw [h'] at this; simp at this


lemma inter_E_eq (U : UnitBundles I) {X : Alloc n m} (hO : ∀ k, X k ⊆ I.graph.E k) {i j : Fin n}
    (hij : i ≠ j) : X i ∩ I.graph.E j = X i ∩ I.graph.Eij i j := by
  ext g
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, mem_Eij_of_mem_E I.graph hij (hO i h1) h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, (Eij_sub_E I.graph j i) (by rw [Eij_comm]; exact h2)⟩

/-- Lemma 2.8. -/
lemma lemma28 (U : UnitBundles I) (X : Alloc n m) (hX : IsOrientation I.graph X ∧ IsUnitary U X)
    (i j : Fin n) (hji : j ≠ i) (henvy : Envies I.v X j i) : Resents U X j i := by
  refine ⟨hji, ?_⟩
  have hO := hX.1.2
  have h25 := lemma25 U X hX i j
  unfold Envies at henvy
  rw [I.supported j (X i), inter_E_eq U hO (Ne.symm hji)] at henvy
  rcases holds_cases hX.2 i j hji with h | h
  · rw [h] at henvy; exact lt_of_lt_of_le henvy (le_aij U j i).1
  · rcases h with h | h
    · rw [h] at henvy; exact absurd henvy (not_lt.2 h25.2)
    · rw [h] at henvy
      exact absurd henvy (not_lt.2 (mono I j (Finset.empty_subset _)))

/-- Observation 2.12. -/
lemma obs212 (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) (w u u' : Fin n)
    (hu : Resents U X u w) (hu' : Resents U X u' w) : u = u' := by
  by_contra hne
  obtain ⟨⟨hA, hO⟩, hU, _, hres⟩ := hX
  have h1 := hres u w hu
  have h2 := hres u' w hu'
  have hwu : w ≠ u := Ne.symm hu.1
  have hwu' : w ≠ u' := Ne.symm hu'.1
  -- a_{w,u} = a_{w,u'} lies in E_{w,u} ∩ E_{w,u'} = ∅
  have hae : U.a w u = ∅ := by
    have hs : U.a w u ⊆ I.graph.Eij w u ∩ I.graph.Eij w u' := by
      intro g hg
      exact Finset.mem_inter.2 ⟨a_sub U w u hg, a_sub U w u' ((h1.symm.trans h2) ▸ hg)⟩
    rw [Finset.disjoint_iff_inter_eq_empty.1 (Eij_disj I.graph w hne)] at hs
    exact Finset.subset_empty.1 hs
  -- then b_{w,u} = E_{w,u}
  have hbe : U.b w u = I.graph.Eij w u := by rw [← U.cover w u, hae, Finset.empty_union]
  have hres' := hu.2
  have hXw : X w = ∅ := h1.trans hae
  rcases holds_cases hU u w (Ne.symm hu.1) with h | h
  · exact absurd hres' (not_lt.2 (mono I u (h ▸ Finset.inter_subset_left)))
  · rcases h with h | h
    · -- u holds b_{w,u} = E_{w,u} ⊇ a_{u,w}
      have : U.a u w ⊆ X u := by
        intro g hg
        have hgE : g ∈ I.graph.Eij u w := a_sub U u w hg
        have : g ∈ X u ∩ I.graph.Eij u w := by
          rw [h, hbe, Eij_comm]; exact hgE
        exact (Finset.mem_inter.1 this).1
      exact absurd hres' (not_lt.2 (mono I u this))
    · -- E_{u,w} unallocated
      refine absurd hres' (not_lt.2 ((hU u).2 _ ⟨u, w, hu.1, Or.inl rfl⟩ ?_))
      rw [Finset.disjoint_left]
      intro g hg ha
      rcases alloc_Eij hO (a_sub U u w hg) ha with h' | h'
      · have : g ∈ X u ∩ I.graph.Eij u w := Finset.mem_inter.2 ⟨h', a_sub U u w hg⟩
        rw [h] at this; simp at this
      · rw [hXw] at h'; simp at h'

/-- Observation 2.11. -/
lemma obs211 (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) : IsEFX I.v X := by
  intro i j hij hse
  obtain ⟨g, hg, hlt⟩ := hse
  have hOU : IsOrientation I.graph X ∧ IsUnitary U X := ⟨hX.1, hX.2.1⟩
  have henv : Envies I.v X i j :=
    lt_of_lt_of_le hlt (mono I i (Finset.erase_subset _ _))
  have hr := lemma28 U X hOU j i hij henv
  have hXj := hX.2.2.2 i j hr
  rw [hXj] at hg hlt
  have hf := (U.feasible j i).2
  apply hf
  exact ⟨g, hg, lt_of_le_of_lt (lemma25 U X hOU j i).1 hlt⟩

/-- Observation 3.2. -/
lemma obs32 (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) :
    (∀ i, Disjoint (Aset U X i) (allocated X)) ∧
    (∀ i, IsResented U X i → (∀ k, Resents U X k i → ¬ IsResented U X k) →
      (∀ y, ¬ Resents U X i y) →
      Disjoint (Cset U X i) (allocated X) ∧ Disjoint (Dset U X i) (allocated X)) := by
  obtain ⟨⟨hA, hO⟩, hU, _, hres⟩ := hX
  constructor
  · intro i
    rw [Finset.disjoint_left]
    intro g hg ha
    simp only [Aset, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff] at hg
    rcases hg with ⟨j, ⟨hji, hi, hj⟩, hgj⟩ | ⟨j, ⟨hji, hi, _⟩, hgE, hgnot⟩
    · have hgE := a_sub U i j hgj
      rcases alloc_Eij hO hgE ha with h | h
      · have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨h, hgE⟩
        rw [hi] at this; simp at this
      · have : g ∈ X j ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨h, hgE⟩
        rw [hj] at this; simp at this
    · rcases alloc_Eij hO hgE ha with h | h
      · have : g ∈ X i ∩ I.graph.Eij i j := Finset.mem_inter.2 ⟨h, hgE⟩
        rw [hi] at this; simp at this
      · exact hgnot h
  · intro i hi hpar hleaf
    obtain ⟨k, hk⟩ := hi
    have hXi := hres k i hk
    -- every resented j ≠ i: E_{i,j} is unallocated
    have key : ∀ j, IsResented U X j → ∀ g ∈ I.graph.Eij i j, g ∉ allocated X := by
      intro j hj g hgE ha
      have hij : i ≠ j := by
        rintro rfl; simp [Eij_self] at hgE
      obtain ⟨k', hk'⟩ := hj
      rcases alloc_Eij hO hgE ha with h | h
      · rw [hXi] at h
        -- g ∈ a_{i,k} ∩ E_{i,j} forces k = j, but j is resented and k is not
        have hkj : k = j := by
          by_contra hkj
          exact Finset.disjoint_left.1 (Eij_disj I.graph i hkj) (a_sub U i k h) hgE
        exact hpar k hk (hkj ▸ ⟨k', hk'⟩)
      · rw [hres k' j hk'] at h
        have hk'i : k' = i := by
          by_contra hne
          exact Finset.disjoint_left.1 (Eij_disj I.graph j hne) (a_sub U j k' h)
            (Eij_comm I.graph i j ▸ hgE)
        exact hleaf j (hk'i ▸ hk')
    constructor
    · rw [Finset.disjoint_left]
      intro g hg ha
      simp only [Cset, Finset.mem_biUnion, resentedSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hg
      obtain ⟨j, hj, hgj⟩ := hg
      exact key j hj g (a_sub U i j hgj) ha
    · rw [Finset.disjoint_left]
      intro g hg ha
      simp only [Dset, Finset.mem_biUnion, resentedSet, Finset.mem_filter, Finset.mem_univ,
        true_and] at hg
      obtain ⟨j, hj, hgj⟩ := hg
      exact key j hj g (b_sub' U j i hgj) ha

end EFXMultigraph.S2

namespace EFXMultigraph.S2

variable {n m : ℕ} {I : MultigraphInstance n m}

/-- In a cycle of `fromRel R`, where `R` has in-degree at most one, the base vertex has an
`R`-predecessor. -/
lemma cyc_pred {R : Fin n → Fin n → Prop} (hin : ∀ w u u', R u w → R u' w → u = u')
    {x : Fin n} (d : (SimpleGraph.fromRel R).Walk x x) (hd : d.IsCycle) : ∃ y, R y x := by
  by_contra hno
  push Not at hno
  have hL := hd.three_le_length
  have key : ∀ i, i < d.length → R (d.getVert i) (d.getVert (i + 1)) := by
    intro i
    induction i with
    | zero =>
      intro h
      have hadj := d.adj_getVert_succ h
      rw [SimpleGraph.fromRel_adj, d.getVert_zero] at hadj
      rw [d.getVert_zero]
      rcases hadj.2 with h' | h'
      · exact h'
      · exact absurd h' (hno _)
    | succ i ih =>
      intro h
      have h1 := ih (by omega)
      have hadj := d.adj_getVert_succ h
      rw [SimpleGraph.fromRel_adj] at hadj
      rcases hadj.2 with h' | h'
      · exact h'
      · exfalso
        have := hin _ _ _ h1 h'
        exact hd.getVert_sub_one_ne_getVert_add_one (i := i + 1) (by omega) (by simpa using this)
  have := key (d.length - 1) (by omega)
  rw [show d.length - 1 + 1 = d.length by omega, d.getVert_length] at this
  exact hno _ this

lemma foldl_upd (X : Alloc n m) (p : ℕ → Fin n) (F : ℕ → Finset (Fin m)) :
    ∀ K, (∀ s t, s < K → t < K → p s = p t → s = t) →
    (∀ t, t < K →
      (List.range K).foldl (fun Z t => Function.update Z (p t) (F t)) X (p t) = F t) ∧
    (∀ x, (∀ t, t < K → p t ≠ x) →
      (List.range K).foldl (fun Z t => Function.update Z (p t) (F t)) X x = X x) := by
  intro K
  induction K with
  | zero => intro _; simp
  | succ K ih =>
    intro hinj
    obtain ⟨ih1, ih2⟩ := ih (fun s t hs ht h => hinj s t (by omega) (by omega) h)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    constructor
    · intro t ht
      by_cases htK : t = K
      · subst htK; simp
      · rw [Function.update_of_ne (fun h => htK (hinj t K (by omega) (by omega) h)),
          ih1 t (by omega)]
    · intro x hx
      rw [Function.update_of_ne (Ne.symm (hx K (by omega))), ih2 x (fun t ht => hx t (by omega))]

lemma holds_of_form (U : UnitBundles I) (x : Fin n) (S : Finset (Fin m))
    (hS : S = ∅ ∨ ∃ l, S = U.a x l ∨ S = U.b l x) (j : Fin n) :
    S ∩ I.graph.Eij x j = U.a x j ∨ S ∩ I.graph.Eij x j = U.b j x ∨
      S ∩ I.graph.Eij x j = ∅ := by
  rcases hS with h | ⟨l, h | h⟩
  · right; right; rw [h, Finset.empty_inter]
  · by_cases hlj : l = j
    · left; rw [h, hlj]; exact Finset.inter_eq_left.2 (a_sub U x j)
    · right; right; rw [h]
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (a_sub U x l) (Eij_disj I.graph x hlj))
  · by_cases hlj : l = j
    · right; left; rw [h, hlj]; exact Finset.inter_eq_left.2 (b_sub' U j x)
    · right; right; rw [h]
      exact Finset.disjoint_iff_inter_eq_empty.1
        (Finset.disjoint_of_subset_left (b_sub' U l x) (Eij_disj I.graph x hlj))

/-- In a unitary orientation, `x → y` forces `a_{x,y}` and `a_{y,x}` to share a good. -/
lemma resent_meet (U : UnitBundles I) (X : Alloc n m)
    (hOU : IsOrientation I.graph X ∧ IsUnitary U X)
    {x y : Fin n} (hr : Resents U X x y) : ¬ Disjoint (U.a x y) (U.a y x) := by
  intro hd
  have hsub : U.a x y ⊆ U.b y x := by
    intro g hg
    have hgE : g ∈ I.graph.Eij y x := a_sub' U x y hg
    rw [← U.cover y x] at hgE
    rcases Finset.mem_union.1 hgE with h | h
    · exact absurd h (Finset.disjoint_left.1 hd hg)
    · exact h
  exact absurd hr.2 (not_lt.2 (le_trans (mono I x hsub) (lemma25 U X hOU y x).1))

/-- `Choose(x)` dominates every unallocated unit bundle when `x` holds nothing and the other
agents satisfy the unit condition towards `x`. -/
lemma choose_dom (U : UnitBundles I) {Y : Alloc n m} (hYE : ∀ k, Y k ⊆ I.graph.E k)
    {x : Fin n} (hx : Y x = ∅)
    (hH : ∀ j, j ≠ x → Y j ∩ I.graph.Eij j x = U.a j x ∨ Y j ∩ I.graph.Eij j x = U.b x j ∨
      Y j ∩ I.graph.Eij j x = ∅)
    {B : Finset (Fin m)} (hB : IsChoose U Y x B) (C : Finset (Fin m)) (hC : U.IsUnit C)
    (hCd : Disjoint C (allocated Y)) : I.v x C ≤ I.v x B := by
  have hmax : ∀ C', FreeCandidate U Y x C' → I.v x C' ≤ I.v x B :=
    fun C' hC' => (hB.1 ⟨C', hC'⟩).2 C' hC'
  have holder : ∀ i j w g, g ∈ I.graph.Eij i j → g ∈ Y w → w = i ∨ w = j := by
    intro i j w g hg hw
    by_contra h; push Not at h
    exact Finset.disjoint_left.1 (Eij_inter_E_of_ne I.graph h.1 h.2) hg (hYE w hw)
  have notfree : ∀ j, j ≠ x → ¬ Disjoint (U.a x j) (allocated Y) →
      Y j ∩ I.graph.Eij j x = U.a j x ∧ ∃ g, g ∈ U.a j x ∧ g ∈ Y j := by
    intro j hj h
    obtain ⟨g, hga, hgal⟩ := Finset.not_disjoint_iff.1 h
    simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hgal
    obtain ⟨w, hw⟩ := hgal
    have hgE := a_sub U x j hga
    rcases holder _ _ w g hgE hw with h' | h'
    · rw [h', hx] at hw; simp at hw
    · rw [h'] at hw
      have hgin : g ∈ Y j ∩ I.graph.Eij j x := Finset.mem_inter.2 ⟨hw, by rw [Eij_comm]; exact hgE⟩
      rcases hH j hj with h'' | h'' | h''
      · rw [h''] at hgin; exact ⟨h'', g, hgin, hw⟩
      · rw [h''] at hgin; exact absurd hgin (Finset.disjoint_left.1 (U.disjoint x j) hga)
      · rw [h''] at hgin; simp at hgin
  obtain ⟨k, l, hkl, hC'⟩ := hC
  by_cases hk : x = k
  · subst hk
    rcases hC' with h | h
    · rw [h]; exact hmax _ ⟨⟨l, Ne.symm hkl, Or.inl rfl⟩, h ▸ hCd⟩
    · rw [h]
      by_cases hfa : Disjoint (U.a x l) (allocated Y)
      · exact le_trans (le_aij U x l).2.2 (hmax _ ⟨⟨l, Ne.symm hkl, Or.inl rfl⟩, hfa⟩)
      · obtain ⟨hYl, _⟩ := notfree l (Ne.symm hkl) hfa
        have hbfree : Disjoint (U.b l x) (allocated Y) := by
          rw [Finset.disjoint_left]
          intro g hgb hgal
          simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hgal
          obtain ⟨w, hw⟩ := hgal
          have hgE := b_sub U l x hgb
          rcases holder _ _ w g hgE hw with h' | h'
          · rw [h'] at hw
            have hgin : g ∈ Y l ∩ I.graph.Eij l x := Finset.mem_inter.2 ⟨hw, hgE⟩
            rw [hYl] at hgin
            exact Finset.disjoint_left.1 (U.disjoint l x) hgin hgb
          · rw [h', hx] at hw; simp at hw
        exact le_trans (bij_le U x l).2 (hmax _ ⟨⟨l, Ne.symm hkl, Or.inr rfl⟩, hbfree⟩)
  by_cases hl : x = l
  · subst hl
    rcases hC' with h | h
    · rw [h]
      by_cases hfa : Disjoint (U.a x k) (allocated Y)
      · exact le_trans (le_aij U x k).1 (hmax _ ⟨⟨k, hkl, Or.inl rfl⟩, hfa⟩)
      · obtain ⟨_, g, hg1, hg2⟩ := notfree k hkl hfa
        exact absurd (mem_allocated hg2) (Finset.disjoint_left.1 hCd (h ▸ hg1))
    · rw [h]; exact hmax _ ⟨⟨k, hkl, Or.inr rfl⟩, h ▸ hCd⟩
  · have hCE : C ⊆ I.graph.Eij k l := by
      rcases hC' with h | h <;> rw [h]
      · exact a_sub U k l
      · exact b_sub U k l
    exact v_of_disj I x _ (Finset.disjoint_of_subset_left hCE (Eij_inter_E_of_ne I.graph hk hl))

end EFXMultigraph.S2

namespace EFXMultigraph.S2

variable {n m : ℕ} {I : MultigraphInstance n m}

lemma lemma42 (U : UnitBundles I) (X : Alloc n m) (hX : IsBasic U X) (r : Fin n)
    (k : ℕ) (p : ℕ → Fin n) (hp : IsCriticalPath U X r k p)
    (B : Finset (Fin m)) (hB : IsChoose U (breakTreeAssign U X k p) (p (k - 1)) B)
    (X' : Alloc n m) (hX' : X' = Function.update (breakTreeAssign U X k p) (p (k - 1)) B) :
    (IsOrientation I.graph X' ∧ IsUnitary U X') ∧
    (∀ t, 1 ≤ t → t ≤ k - 2 → ∀ y, ¬ Resents U X' (p t) y) ∧
    (∀ t, (t ≤ k - 3 ∨ t = k - 1) → ¬ IsResented U X' (p t)) ∧
    (∀ x, x ≠ p (k - 1) → ∀ y, ¬ Resents U X x y → ¬ Resents U X' x y) ∧
    ResentForest U X' := by
  have hbasic : IsBasic U X := hX
  obtain ⟨⟨hA, hE⟩, hU, hF, hres⟩ := hX
  obtain ⟨hk3, hp0, hrnr, hpres, _, _, hpmax, _⟩ := hp
  have hOU : IsOrientation I.graph X ∧ IsUnitary U X := ⟨⟨hA, hE⟩, hU⟩
  set Y := breakTreeAssign U X k p with hYdef
  -- the path: resenters and injectivity
  have hpr : ∀ t, 1 ≤ t → t < k → Resents U X (p (t - 1)) (p t) := fun t h1 h2 => by
    have := hpres (t - 1) (by omega); rwa [show t - 1 + 1 = t by omega] at this
  have huniq : ∀ t u, t < k → Resents U X u (p t) → 1 ≤ t ∧ u = p (t - 1) := by
    intro t u ht hu
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0; rw [hp0] at hu; exact absurd ⟨u, hu⟩ hrnr
    · exact ⟨hpos, obs212 U X hbasic _ _ _ hu (hpr t hpos ht)⟩
  have hinj : ∀ s t, s < k → t < k → p s = p t → s = t := by
    intro s
    induction s with
    | zero =>
      intro t _ ht h
      by_contra hne
      have := hpr t (by omega) ht
      rw [← h, hp0] at this
      exact hrnr ⟨_, this⟩
    | succ s ih =>
      intro t hs ht h
      rcases Nat.eq_zero_or_pos t with h0 | hpos
      · subst h0
        have := hpr (s + 1) (by omega) hs
        rw [h, hp0] at this
        exact absurd ⟨_, this⟩ hrnr
      · have h1 := hpr (s + 1) (by omega) hs
        have h2 := hpr t hpos ht
        rw [h] at h1
        have h3 := obs212 U X hbasic _ _ _ h1 h2
        have := ih (t - 1) (by omega) (by omega) (by simpa using h3)
        omega
  -- the allocation `Y` before `Choose`
  have hfold := foldl_upd X p (fun t => U.a (p t) (p (t + 1))) (k - 1)
    (fun s t hs ht h => hinj s t (by omega) (by omega) h)
  have hY1 : ∀ t, t < k - 1 → Y (p t) = U.a (p t) (p (t + 1)) := by
    intro t ht
    simp only [hYdef, breakTreeAssign]
    rw [Function.update_of_ne (fun h => by have := hinj t (k - 1) (by omega) (by omega) h; omega)]
    exact hfold.1 t ht
  have hY2 : Y (p (k - 1)) = ∅ := by simp [hYdef, breakTreeAssign]
  have hY3 : ∀ x, (∀ t, t < k → p t ≠ x) → Y x = X x := by
    intro x hx
    simp only [hYdef, breakTreeAssign]
    rw [Function.update_of_ne (Ne.symm (hx (k - 1) (by omega)))]
    exact hfold.2 x (fun t ht => hx t (by omega))
  have hX'K : X' (p (k - 1)) = B := by rw [hX']; simp
  have hX'o : ∀ x, x ≠ p (k - 1) → X' x = Y x := fun x hx => by
    rw [hX', Function.update_of_ne hx]
  have hBc : B = ∅ ∨ FreeCandidate U Y (p (k - 1)) B := by
    by_cases h : ∃ B', FreeCandidate U Y (p (k - 1)) B'
    · exact Or.inr (hB.1 h).1
    · exact Or.inl (hB.2 h)
  have hBmax : ∀ C, FreeCandidate U Y (p (k - 1)) C → I.v (p (k - 1)) C ≤ I.v (p (k - 1)) B :=
    fun C hC => (hB.1 ⟨C, hC⟩).2 C hC
  have hYE : ∀ x, Y x ⊆ I.graph.E x := by
    intro x
    by_cases hx : ∃ t, t < k ∧ p t = x
    · obtain ⟨t, ht, rfl⟩ := hx
      by_cases htK : t = k - 1
      · subst htK; rw [hY2]; exact Finset.empty_subset _
      · rw [hY1 t (by omega)]; exact (a_sub U _ _).trans (Eij_sub_E _ _ _)
    · push Not at hx
      rw [hY3 x hx]; exact hE x
  have hYH : ∀ x j, j ≠ x → Y x ∩ I.graph.Eij x j = U.a x j ∨
      Y x ∩ I.graph.Eij x j = U.b j x ∨ Y x ∩ I.graph.Eij x j = ∅ := by
    intro x j hjx
    by_cases hp' : ∃ t, t < k ∧ p t = x
    · obtain ⟨t, ht, rfl⟩ := hp'
      apply holds_of_form
      by_cases htK : t = k - 1
      · subst htK; exact Or.inl hY2
      · exact Or.inr ⟨_, Or.inl (hY1 t (by omega))⟩
    · push Not at hp'; rw [hY3 x hp']; exact (hU x).1 j hjx
  have hYA : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    have hpathoff : ∀ t, t < k → ∀ j, (∀ s, s < k → p s ≠ j) → Disjoint (Y (p t)) (Y j) := by
      intro t ht j hj
      by_cases htK : t = k - 1
      · subst htK; rw [hY2]; exact Finset.disjoint_empty_left _
      · rw [hY1 t (by omega), hY3 j hj]
        exact Finset.disjoint_of_subset_left (a_sub U _ _) (Finset.disjoint_of_subset_right (hE j)
          (Eij_inter_E_of_ne I.graph (hj t ht).symm (hj (t + 1) (by omega)).symm))
    have hpathpath : ∀ s t, s < k → t < k → s ≠ t → Disjoint (Y (p s)) (Y (p t)) := by
      intro s t hs ht hst
      by_cases hsK : s = k - 1
      · subst hsK; rw [hY2]; exact Finset.disjoint_empty_left _
      by_cases htK : t = k - 1
      · subst htK; rw [hY2]; exact Finset.disjoint_empty_right _
      rw [hY1 s (by omega), hY1 t (by omega)]
      by_cases hts : t = s + 1
      · refine Finset.disjoint_of_subset_left ((a_sub U _ _).trans (Eij_sub_E _ _ _)) ?_
        exact (Finset.disjoint_of_subset_left (a_sub U _ _) (Eij_inter_E_of_ne I.graph
          (fun h => hst (hinj s t hs ht h))
          (fun h => by have := hinj s (t + 1) hs (by omega) h; omega))).symm
      · refine Finset.disjoint_of_subset_right ((a_sub U _ _).trans (Eij_sub_E _ _ _)) ?_
        exact Finset.disjoint_of_subset_left (a_sub U _ _) (Eij_inter_E_of_ne I.graph
          (fun h => hst (hinj s t hs ht h.symm))
          (fun h => by have := hinj t (s + 1) ht (by omega) h; omega))
    intro i j hij
    by_cases hi : ∃ t, t < k ∧ p t = i
    · obtain ⟨s, hs, rfl⟩ := hi
      by_cases hj : ∃ t, t < k ∧ p t = j
      · obtain ⟨t, ht, rfl⟩ := hj
        exact hpathpath s t hs ht (fun h => hij (by rw [h]))
      · push Not at hj; exact hpathoff s hs j hj
    · push Not at hi
      by_cases hj : ∃ t, t < k ∧ p t = j
      · obtain ⟨t, ht, rfl⟩ := hj
        exact (hpathoff t ht i hi).symm
      · push Not at hj
        rw [hY3 i hi, hY3 j hj]; exact hA hij
  have hYX' : ∀ x, Y x ⊆ X' x := by
    intro x
    by_cases hx : x = p (k - 1)
    · subst hx; rw [hY2]; exact Finset.empty_subset _
    · rw [hX'o x hx]
  have hallocYX' : allocated Y ⊆ allocated X' := by
    intro g hg
    simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg ⊢
    obtain ⟨x, hx⟩ := hg; exact ⟨x, hYX' x hx⟩
  -- (1) orientation
  have hX'E : ∀ x, X' x ⊆ I.graph.E x := by
    intro x
    by_cases hx : x = p (k - 1)
    · subst hx; rw [hX'K]
      rcases hBc with h | ⟨⟨l, _, h | h⟩, _⟩
      · rw [h]; exact Finset.empty_subset _
      · rw [h]; exact (a_sub U _ _).trans (Eij_sub_E _ _ _)
      · rw [h]; exact (b_sub' U _ _).trans (Eij_sub_E _ _ _)
    · rw [hX'o x hx]; exact hYE x
  have hX'A : IsAllocation X' := by
    intro i j hij
    have key : ∀ j, j ≠ p (k - 1) → Disjoint (X' (p (k - 1))) (X' j) := by
      intro j hj
      rw [hX'K, hX'o j hj]
      rcases hBc with h | h
      · rw [h]; exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_of_subset_right (fun g hg => by
          simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hg⟩) h.2
    by_cases hi : i = p (k - 1)
    · subst hi; exact key j (Ne.symm hij)
    by_cases hj : j = p (k - 1)
    · subst hj; exact (key i hij).symm
    rw [hX'o i hi, hX'o j hj]; exact hYA i j hij
  -- values do not decrease off the last vertex
  have hmono : ∀ x, x ≠ p (k - 1) → I.v x (X x) ≤ I.v x (X' x) := by
    intro x hx
    rw [hX'o x hx]
    by_cases hp' : ∃ t, t < k ∧ p t = x
    · obtain ⟨t, ht, rfl⟩ := hp'
      have htK : t < k - 1 := by
        by_contra h; exact hx (by rw [show t = k - 1 by omega])
      rw [hY1 t htK]; exact (hpres t (by omega)).2.le
    · push Not at hp'; rw [hY3 x hp']
  -- (4)
  have h4 : ∀ x, x ≠ p (k - 1) → ∀ y, ¬ Resents U X x y → ¬ Resents U X' x y := by
    intro x hx y hn hr'
    exact hn ⟨hr'.1, lt_of_le_of_lt (hmono x hx) hr'.2⟩
  -- unitary
  have hX'H : ∀ x j, j ≠ x → X' x ∩ I.graph.Eij x j = U.a x j ∨
      X' x ∩ I.graph.Eij x j = U.b j x ∨ X' x ∩ I.graph.Eij x j = ∅ := by
    intro x j hjx
    by_cases hx : x = p (k - 1)
    · subst hx; rw [hX'K]
      apply holds_of_form
      rcases hBc with h | ⟨⟨l, _, h⟩, _⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, h⟩
    · rw [hX'o x hx]; exact hYH x j hjx
  have hX'U : IsUnitary U X' := by
    intro x
    refine ⟨fun j hjx => hX'H x j hjx, fun C hC hCd => ?_⟩
    by_cases hx : x = p (k - 1)
    · subst hx; rw [hX'K]
      exact choose_dom U hYE hY2 (fun j hj => hYH j _ (Ne.symm hj)) hB C hC
        (Finset.disjoint_of_subset_right hallocYX' hCd)
    · obtain ⟨k', l, hkl, hC'⟩ := hC
      have hdom : ∀ y, y ≠ x → (C = U.a x y ∨ C = U.b x y ∨ C = U.a y x ∨ C = U.b y x) →
          I.v x C ≤ I.v x (X' x) := by
        intro y hyx hCy
        have hle : I.v x C ≤ I.v x (U.a x y) := by
          rcases hCy with h | h | h | h <;> rw [h]
          · exact (le_aij U x y).2.2
          · exact (le_aij U x y).1
          · exact (le_aij U x y).2.1
        by_cases hres' : Resents U X x y
        · have hXy := hres x y hres'
          by_cases hyp : ∃ t, t < k ∧ p t = y
          · obtain ⟨t, ht, rfl⟩ := hyp
            obtain ⟨h1, hxe⟩ := huniq t x ht hres'
            subst hxe
            rw [hX'o _ hx, hY1 (t - 1) (by omega), show t - 1 + 1 = t by omega]
            exact hle
          · push Not at hyp
            have hyK : y ≠ p (k - 1) := fun h => hyp (k - 1) (by omega) h.symm
            have hX'y : X' y = U.a y x := by rw [hX'o y hyK, hY3 y hyp, hXy]
            have hsub : U.a y x ⊆ allocated X' := fun g hg => mem_allocated (hX'y ▸ hg)
            have hb : I.v x (U.b y x) ≤ I.v x (X' x) :=
              le_trans (lemma25 U X hOU y x).1 (hmono x hx)
            rcases hCy with h | h | h | h
            · exfalso
              obtain ⟨g, hg1, hg2⟩ := Finset.not_disjoint_iff.1 (resent_meet U X hOU hres')
              exact Finset.disjoint_left.1 hCd (h ▸ hg1) (hsub hg2)
            · rw [h]; exact le_trans (bij_le U x y).2 hb
            · have hC0 : C = ∅ := Finset.eq_empty_of_forall_notMem
                (fun g hg => Finset.disjoint_left.1 hCd hg (hsub (h ▸ hg)))
              rw [hC0]; exact mono I x (Finset.empty_subset _)
            · rw [h]; exact hb
        · have hxy : I.v x (U.a x y) ≤ I.v x (X x) := by
            by_contra hlt; exact hres' ⟨Ne.symm hyx, lt_of_not_ge hlt⟩
          exact le_trans hle (le_trans hxy (hmono x hx))
      rcases hC' with h | h
      · by_cases hk : k' = x
        · subst hk; exact hdom l (Ne.symm hkl) (Or.inl h)
        by_cases hl : l = x
        · subst hl; exact hdom k' hkl (Or.inr (Or.inr (Or.inl h)))
        rw [h]
        exact v_of_disj I x _ (Finset.disjoint_of_subset_left (a_sub U k' l)
          (Eij_inter_E_of_ne I.graph (Ne.symm hk) (Ne.symm hl)))
      · by_cases hk : k' = x
        · subst hk; exact hdom l (Ne.symm hkl) (Or.inr (Or.inl h))
        by_cases hl : l = x
        · subst hl; exact hdom k' hkl (Or.inr (Or.inr (Or.inr h)))
        rw [h]
        exact v_of_disj I x _ (Finset.disjoint_of_subset_left (b_sub U k' l)
          (Eij_inter_E_of_ne I.graph (Ne.symm hk) (Ne.symm hl)))
  -- (2)
  have h2 : ∀ t, 1 ≤ t → t ≤ k - 2 → ∀ y, ¬ Resents U X' (p t) y := by
    intro t h1 h2 y hr'
    have htK : p t ≠ p (k - 1) := fun h => by
      have := hinj t (k - 1) (by omega) (by omega) h; omega
    unfold Resents at hr'
    rw [hX'o _ htK, hY1 t (by omega)] at hr'
    by_cases hrx : Resents U X (p t) y
    · exact absurd hr'.2 (not_lt.2 (hpmax t h1 (by omega) y hrx))
    · exact hrx ⟨hr'.1, lt_trans (hpres t (by omega)).2 hr'.2⟩
  -- the last vertex resents nobody holding nothing of the shared edge
  have hholder : ∀ i j w g, g ∈ I.graph.Eij i j → g ∈ Y w → w = i ∨ w = j := by
    intro i j w g hg hw
    by_contra h; push Not at h
    exact Finset.disjoint_left.1 (Eij_inter_E_of_ne I.graph h.1 h.2) hg (hYE w hw)
  have hnoRK : ∀ z, z ≠ p (k - 1) → Disjoint (Y z) (I.graph.Eij z (p (k - 1))) →
      ¬ Resents U X' (p (k - 1)) z := by
    intro z hz hd hr'
    have hfree : Disjoint (U.a (p (k - 1)) z) (allocated Y) := by
      rw [Finset.disjoint_left]
      intro g hg hal
      simp only [allocated, Finset.mem_biUnion, Finset.mem_univ, true_and] at hal
      obtain ⟨w, hw⟩ := hal
      have hgE := a_sub U _ _ hg
      rcases hholder _ _ w g hgE hw with h | h
      · rw [h, hY2] at hw; simp at hw
      · rw [h] at hw
        exact Finset.disjoint_left.1 hd hw (by rw [Eij_comm]; exact hgE)
    have := hBmax _ ⟨⟨z, hz, Or.inl rfl⟩, hfree⟩
    unfold Resents at hr'
    rw [hX'K] at hr'
    exact absurd hr'.2 (not_lt.2 this)
  have hpredno : ∀ t, 1 ≤ t → t < k → ¬ Resents U X' (p (t - 1)) (p t) := by
    intro t h1 ht hr'
    have hne : p (t - 1) ≠ p (k - 1) := fun h => by
      have := hinj _ _ (by omega) (by omega) h; omega
    unfold Resents at hr'
    rw [hX'o _ hne, hY1 (t - 1) (by omega), show t - 1 + 1 = t by omega] at hr'
    exact lt_irrefl _ hr'.2
  -- (3)
  have h3 : ∀ t, (t ≤ k - 3 ∨ t = k - 1) → ¬ IsResented U X' (p t) := by
    rintro t ht ⟨u, hu⟩
    by_cases huK : u = p (k - 1)
    · subst huK
      have htK : t ≤ k - 3 := by
        rcases ht with h | h
        · exact h
        · subst h; exact absurd rfl hu.1
      refine hnoRK (p t) (fun h => by have := hinj _ _ (by omega) (by omega) h; omega) ?_ hu
      rw [hY1 t (by omega)]
      exact Finset.disjoint_of_subset_left (a_sub U _ _) (Eij_disj I.graph (p t)
        (fun h => by have := hinj _ _ (by omega) (by omega) h; omega))
    · by_cases hut : 1 ≤ t ∧ u = p (t - 1)
      · obtain ⟨h1, rfl⟩ := hut
        exact hpredno t h1 (by omega) hu
      · exact h4 u huK (p t) (fun hX => hut (huniq t u (by omega) hX)) hu
  -- (5)
  have hK_nr : ¬ IsResented U X' (p (k - 1)) := h3 (k - 1) (Or.inr rfl)
  have hsub' : ∀ x y, Resents U X' x y → x ≠ p (k - 1) → Resents U X x y := by
    intro x y h hx; by_contra hn; exact h4 x hx y hn h
  have half : ∀ w u', u' ≠ p (k - 1) → Resents U X' (p (k - 1)) w →
      Resents U X' u' w → False := by
    intro w u' hu' h1 h2
    have h2X := hsub' _ _ h2 hu'
    by_cases hw : ∃ t, t < k ∧ p t = w
    · obtain ⟨t, ht, rfl⟩ := hw
      obtain ⟨ht1, rfl⟩ := huniq t u' ht h2X
      exact hpredno t ht1 ht h2
    · push Not at hw
      have hwK : w ≠ p (k - 1) := fun h => hw (k - 1) (by omega) h.symm
      refine hnoRK w hwK ?_ h1
      rw [hY3 w hw, hres u' w h2X]
      exact Finset.disjoint_of_subset_left (a_sub U _ _) (Eij_disj I.graph w hu')
  have hin' : ∀ w u u', Resents U X' u w → Resents U X' u' w → u = u' := by
    intro w u u' h1 h2
    by_cases hu : u = p (k - 1)
    · by_cases hu' : u' = p (k - 1)
      · rw [hu, hu']
      · subst hu; exact (half w u' hu' h1 h2).elim
    · by_cases hu' : u' = p (k - 1)
      · subst hu'; exact (half w u hu h2 h1).elim
      · exact obs212 U X hbasic w u u' (hsub' _ _ h1 hu) (hsub' _ _ h2 hu')
  have h5 : ResentForest U X' := by
    refine ⟨?_, ?_⟩
    · intro v c hc
      by_cases hK : p (k - 1) ∈ c.support
      · obtain ⟨y, hy⟩ := cyc_pred hin' (c.rotate (p (k - 1)) hK) (hc.rotate hK)
        exact hK_nr ⟨y, hy⟩
      · have hedge : ∀ e, e ∈ c.edges → e ∈ (SimpleGraph.fromRel (Resents U X)).edgeSet := by
          intro e he
          refine Sym2.ind (fun a b he => ?_) e he
          have ha := c.fst_mem_support_of_mem_edges he
          have hb := c.snd_mem_support_of_mem_edges he
          have hadj := c.edges_subset_edgeSet he
          rw [SimpleGraph.mem_edgeSet, SimpleGraph.fromRel_adj] at hadj ⊢
          refine ⟨hadj.1, ?_⟩
          rcases hadj.2 with h | h
          · exact Or.inl (hsub' _ _ h (fun e => hK (e ▸ ha)))
          · exact Or.inr (hsub' _ _ h (fun e => hK (e ▸ hb)))
        exact hF.1 (c.transfer _ hedge) (hc.transfer hedge)
    · intro u w h1 h2
      have hu : u ≠ p (k - 1) := fun h => hK_nr ⟨w, h ▸ h2⟩
      have hw : w ≠ p (k - 1) := fun h => hK_nr ⟨u, h ▸ h1⟩
      exact hF.2 u w (hsub' _ _ h1 hu) (hsub' _ _ h2 hw)
  exact ⟨⟨⟨hX'A, hX'E⟩, hX'U⟩, h2, h3, h4, h5⟩

end EFXMultigraph.S2

open EFXMultigraph in
theorem solution {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (r : Fin n) (hr : ¬ IsResented U X r)
    (hH : TreeHeightGtOne U X r) (k : ℕ) (p : ℕ → Fin n) (hp : IsCriticalPath U X r k p)
    (B : Finset (Fin m)) (hB : IsChoose U (breakTreeAssign U X k p) (p (k - 1)) B)
    (X' : Alloc n m) (hX' : X' = Function.update (breakTreeAssign U X k p) (p (k - 1)) B) :
    (IsOrientation I.graph X' ∧ IsUnitary U X') ∧
    (∀ t, 1 ≤ t → t ≤ k - 2 → ∀ y, ¬ Resents U X' (p t) y) ∧
    (∀ t, (t ≤ k - 3 ∨ t = k - 1) → ¬ IsResented U X' (p t)) ∧
    (∀ x, x ≠ p (k - 1) → ∀ y, ¬ Resents U X x y → ¬ Resents U X' x y) ∧
    ResentForest U X' :=
  EFXMultigraph.S2.lemma42 U X hX r k p hp B hB X' hX'
