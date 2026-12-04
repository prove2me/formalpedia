-- Prove2me | solution 1 for EvenCycleTuran.C4Count.lower_bound_bipartite
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:33:00.693151+00:00
-- url     : https://prove2.me/submissions/c1df9f50-210e-4d8b-9116-9a7aaadc83b5

import Mathlib
import Definitions.hex_8e.hex_74.Def_EvenCycleTuran_C4Count_Setting

open Finset SimpleGraph

namespace EvenCycleC4Aux

section Template

variable {W V : Type*} {T : SimpleGraph W} {A : SimpleGraph V}

lemma toSubgraph_adj (f : Copy T A) (a b : W) :
    f.toSubgraph.Adj (f a) (f b) ↔ T.Adj a b := by
  simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom]
  constructor
  · rintro ⟨x, y, h, hx, hy⟩
    rw [f.injective hx, f.injective hy] at h
    exact h
  · intro h
    exact ⟨a, b, h, rfl, rfl⟩

lemma toSubgraph_verts (f : Copy T A) : f.toSubgraph.verts = Set.range f := by
  simp [Subgraph.map_verts]

lemma comp_iso_toSubgraph (f : Copy T A) (σ : T ≃g T) :
    (f.comp σ.toCopy).toSubgraph = f.toSubgraph := by
  ext u v
  · simp only [toSubgraph_verts, Copy.coe_comp]
    show u ∈ Set.range (f ∘ σ) ↔ _
    rw [σ.surjective.range_comp]
  · simp only [Subgraph.map_adj, Subgraph.top_adj, Relation.Map, Copy.coe_toHom, Copy.comp_apply]
    constructor
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ x, σ y, σ.map_adj_iff.mpr h, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl⟩
      exact ⟨σ.symm x, σ.symm y, σ.symm.map_adj_iff.mpr h, by simp, by simp⟩

variable [Fintype W] [Fintype V]

omit [Fintype V] in
lemma fiber_card (f : Copy T A) [Fintype (Copy T A)] [DecidableEq A.Subgraph] :
    #{g : Copy T A | g.toSubgraph = f.toSubgraph} = Nat.card (T ≃g T) := by
  classical
  have hmem : ∀ g : Copy T A, g.toSubgraph = f.toSubgraph → ∀ a, ∃ b, f b = g a := by
    intro g hg a
    have : g a ∈ g.toSubgraph.verts := by rw [toSubgraph_verts]; exact ⟨a, rfl⟩
    rw [hg, toSubgraph_verts] at this
    exact this
  let Φ : (T ≃g T) → {g : Copy T A // g.toSubgraph = f.toSubgraph} :=
    fun σ => ⟨f.comp σ.toCopy, comp_iso_toSubgraph f σ⟩
  have hinj : Function.Injective Φ := by
    intro σ τ h
    ext a
    have := congrArg (fun g : {g : Copy T A // g.toSubgraph = f.toSubgraph} => g.1 a) h
    exact f.injective (by simpa [Φ, Copy.comp_apply] using this)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g, hg⟩
    choose s hs using hmem g hg
    have sinj : Function.Injective s := by
      intro a b h
      apply g.injective
      simp only [Copy.coe_toHom]
      rw [← hs a, ← hs b, h]
    let e : W ≃ W := Equiv.ofBijective s (Finite.injective_iff_bijective.mp sinj)
    let σ : T ≃g T :=
      { toEquiv := e
        map_rel_iff' := by
          intro a b
          change T.Adj (s a) (s b) ↔ T.Adj a b
          rw [← toSubgraph_adj f, hs, hs, ← hg, toSubgraph_adj] }
    refine ⟨σ, ?_⟩
    apply Subtype.ext
    ext a
    simp [Φ, Copy.comp_apply, σ, e, hs]
  rw [Nat.card_eq_of_bijective Φ ⟨hinj, hsurj⟩, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

lemma labelled_eq : A.labelledCopyCount T = Nat.card (T ≃g T) * A.copyCount T := by
  classical
  rw [copyCount_eq_card_image_copyToSubgraph, labelledCopyCount]
  rw [show Fintype.card (Copy T A) = #(univ : Finset (Copy T A)) from rfl,
    card_eq_sum_card_image Copy.toSubgraph univ, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl ?_
  intro S hS
  obtain ⟨f, -, rfl⟩ := mem_image.mp hS
  exact fiber_card f

end Template

lemma aut_c4 : Nat.card (cycleGraph 4 ≃g cycleGraph 4) = 8 := by
  let e : (cycleGraph 4 ≃g cycleGraph 4) ≃ {σ : Equiv.Perm (Fin 4) //
      ∀ a b, (cycleGraph 4).Adj (σ a) (σ b) ↔ (cycleGraph 4).Adj a b} :=
    { toFun := fun σ => ⟨σ.toEquiv, fun a b => σ.map_rel_iff'⟩
      invFun := fun s => ⟨s.1, fun {a b} => s.2 a b⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- 4-tuples `(a, x, b, y)` forming a labelled 4-cycle `a x b y`. -/
def c4Set : Finset (V × V × V × V) :=
  univ.filter (fun q => q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ G.Adj q.1 q.2.1 ∧
    G.Adj q.2.1 q.2.2.1 ∧ G.Adj q.2.2.1 q.2.2.2 ∧ G.Adj q.2.2.2 q.1)

lemma c4_mem (f : Copy (cycleGraph 4) G) : (f 0, f 1, f 2, f 3) ∈ c4Set G := by
  have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
    fun i j h => f.toHom.map_adj h
  simp only [c4Set, mem_filter, mem_univ, true_and]
  exact ⟨fun h => absurd (f.injective h) (by decide), fun h => absurd (f.injective h)
    (by decide), hadj 0 1 (by decide), hadj 1 2 (by decide), hadj 2 3 (by decide),
    hadj 3 0 (by decide)⟩

lemma c4_adj (q : V × V × V × V) (hq : q ∈ c4Set G) (i j : Fin 4)
    (h : (cycleGraph 4).Adj i j) :
    G.Adj (![q.1, q.2.1, q.2.2.1, q.2.2.2] i) (![q.1, q.2.1, q.2.2.1, q.2.2.2] j) := by
  obtain ⟨a, x, b, y⟩ := q
  simp only [c4Set, mem_filter, mem_univ, true_and] at hq
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := hq
  fin_cases i <;> fin_cases j <;> first
    | exact absurd h (by decide)
    | simp [h1, h2, h3, h4, h1.symm, h2.symm, h3.symm, h4.symm]

lemma c4_inj (q : V × V × V × V) (hq : q ∈ c4Set G) :
    Function.Injective ![q.1, q.2.1, q.2.2.1, q.2.2.2] := by
  obtain ⟨a, x, b, y⟩ := q
  simp only [c4Set, mem_filter, mem_univ, true_and] at hq
  obtain ⟨hab, hxy, h1, h2, h3, h4⟩ := hq
  have := G.ne_of_adj h1
  have := G.ne_of_adj h2
  have := G.ne_of_adj h3
  have := G.ne_of_adj h4
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

/-- The labelled C₄ through `a x b y`. -/
def c4Copy (q : V × V × V × V) (hq : q ∈ c4Set G) : Copy (cycleGraph 4) G :=
  ⟨⟨![q.1, q.2.1, q.2.2.1, q.2.2.2], fun {i j} h => c4_adj G q hq i j h⟩, c4_inj G q hq⟩

/-- Labelled C₄'s are the 4-tuples of `c4Set`. -/
def c4Equiv : Copy (cycleGraph 4) G ≃ {q // q ∈ c4Set G} where
  toFun f := ⟨(f 0, f 1, f 2, f 3), c4_mem G f⟩
  invFun q := c4Copy G q.1 q.2
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by
    obtain ⟨⟨a, x, b, y⟩, hq⟩ := q
    rfl

lemma labelled_card : G.labelledCopyCount (cycleGraph 4) = #(c4Set G) := by
  classical
  have h := (Fintype.card_congr (c4Equiv G)).trans (Fintype.card_coe _)
  unfold labelledCopyCount
  convert h using 2

lemma fiber_c4 (a b : V) (hab : a ≠ b) :
    #((c4Set G).filter (fun q => (q.1, q.2.2.1) = (a, b))) =
      #((G.neighborFinset a ∩ G.neighborFinset b).offDiag) := by
  refine card_nbij' (fun q => (q.2.1, q.2.2.2)) (fun p => (a, p.1, b, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a', x, b', y⟩ hq
    simp only [c4Set, mem_filter, mem_univ, true_and, Prod.mk.injEq, coe_filter,
      Set.mem_ofPred_eq] at hq
    obtain ⟨⟨-, hxy, h1, h2, h3, h4⟩, rfl, rfl⟩ := hq
    simp only [coe_offDiag, Set.mem_offDiag, coe_inter, Set.mem_inter_iff, mem_coe,
      mem_neighborFinset]
    exact ⟨⟨h1, h2.symm⟩, ⟨h4.symm, h3⟩, hxy⟩
  · rintro ⟨x, y⟩ hp
    simp only [coe_offDiag, Set.mem_offDiag, coe_inter, Set.mem_inter_iff, mem_coe,
      mem_neighborFinset] at hp
    obtain ⟨⟨h1, h2⟩, ⟨h4, h3⟩, hxy⟩ := hp
    simp only [c4Set, coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq,
      and_true]
    exact ⟨hab, hxy, h1, h2.symm, h3, h4.symm⟩
  · rintro ⟨a', x, b', y⟩ hq
    simp only [c4Set, mem_filter, mem_univ, true_and, Prod.mk.injEq, coe_filter,
      Set.mem_ofPred_eq] at hq
    obtain ⟨-, rfl, rfl⟩ := hq
    rfl
  · rintro ⟨x, y⟩ -
    rfl

/-- Labelled C₄'s: ordered pairs `(a, b)` of distinct vertices, then two distinct common
neighbours. -/
lemma labelled_sum : G.labelledCopyCount (cycleGraph 4) =
    ∑ q ∈ (univ : Finset V).offDiag,
      (EvenCycleTuran.C4Count.codeg G q.1 q.2 * EvenCycleTuran.C4Count.codeg G q.1 q.2 -
        EvenCycleTuran.C4Count.codeg G q.1 q.2) := by
  rw [labelled_card, card_eq_sum_card_fiberwise (f := fun q => (q.1, q.2.2.1))
    (t := (univ : Finset V).offDiag)]
  · refine sum_congr rfl ?_
    rintro ⟨a, b⟩ hab
    rw [fiber_c4 G a b (by simpa using hab), offDiag_card]
    rfl
  · rintro ⟨a, x, b, y⟩ hq
    simp only [c4Set, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hq
    simp [hq.1]

section Bip

open EvenCycleTuran.C4Count

lemma card_lt (n m : ℕ) (hm : m ≤ n) : #(univ.filter (fun v : Fin n => (v : ℕ) < m)) = m := by
  rw [Fin.card_filter_val_lt]; omega

lemma card_ge (n m : ℕ) (hm : m ≤ n) :
    #(univ.filter (fun v : Fin n => ¬ (v : ℕ) < m)) = n - m := by
  have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (p := fun v : Fin n => (v : ℕ) < m)
  rw [card_univ, Fintype.card_fin, card_lt n m hm] at this
  omega

lemma codeg_bip (n m : ℕ) (hm : m ≤ n) (a b : Fin n) :
    codeg (bipGraph n m) a b =
      if (a : ℕ) < m ∧ (b : ℕ) < m then n - m
      else if ¬ (a : ℕ) < m ∧ ¬ (b : ℕ) < m then m else 0 := by
  unfold codeg
  have hmem : ∀ w, w ∈ (bipGraph n m).neighborFinset a ∩ (bipGraph n m).neighborFinset b ↔
      (((a : ℕ) < m ↔ ¬ (w : ℕ) < m) ∧ ((b : ℕ) < m ↔ ¬ (w : ℕ) < m)) := by
    intro w
    simp only [mem_inter, mem_neighborFinset]
    rfl
  split_ifs with h1 h2
  · rw [show (bipGraph n m).neighborFinset a ∩ (bipGraph n m).neighborFinset b =
        univ.filter (fun v : Fin n => ¬ (v : ℕ) < m) from ?_, card_ge n m hm]
    ext w
    rw [hmem]; simp only [mem_filter, mem_univ, true_and]
    by_cases hw : (w : ℕ) < m <;> simp_all
  · rw [show (bipGraph n m).neighborFinset a ∩ (bipGraph n m).neighborFinset b =
        univ.filter (fun v : Fin n => (v : ℕ) < m) from ?_, card_lt n m hm]
    ext w
    rw [hmem]; simp only [mem_filter, mem_univ, true_and]
    obtain ⟨ha, hb⟩ := h2
    by_cases hw : (w : ℕ) < m <;> simp [ha, hb, hw]
  · rw [card_eq_zero]; ext w
    rw [hmem]; simp only [Finset.notMem_empty, iff_false]
    by_cases hw : (w : ℕ) < m <;> by_cases ha : (a : ℕ) < m <;> simp_all

lemma bip_sum (n m : ℕ) (hm : m ≤ n) :
    ∑ q ∈ (univ : Finset (Fin n)).offDiag,
      (codeg (bipGraph n m) q.1 q.2 * codeg (bipGraph n m) q.1 q.2 - codeg (bipGraph n m) q.1 q.2) =
      2 * ((m * m - m) * ((n - m) * (n - m) - (n - m))) := by
  set A := univ.filter (fun v : Fin n => (v : ℕ) < m)
  set B := univ.filter (fun v : Fin n => ¬ (v : ℕ) < m)
  simp only [codeg_bip n m hm]
  have hdisj : Disjoint A.offDiag B.offDiag := by
    rw [Finset.disjoint_left]
    intro q hA hB
    simp only [mem_offDiag, A, B, mem_filter, mem_univ, true_and] at hA hB
    exact hB.1 hA.1
  rw [← sum_subset (s₁ := A.offDiag ∪ B.offDiag) (s₂ := (univ : Finset (Fin n)).offDiag),
    sum_union hdisj]
  · rw [sum_congr rfl (g := fun _ => (n - m) * (n - m) - (n - m)),
      sum_congr rfl (s₁ := B.offDiag) (g := fun _ => m * m - m), sum_const, sum_const,
      offDiag_card, offDiag_card, card_lt n m hm, card_ge n m hm, smul_eq_mul, smul_eq_mul]
    · ring
    · intro q hq
      simp only [mem_offDiag, B, mem_filter, mem_univ, true_and] at hq
      rw [if_neg (by tauto), if_pos ⟨hq.1, hq.2.1⟩]
    · intro q hq
      simp only [mem_offDiag, A, mem_filter, mem_univ, true_and] at hq
      rw [if_pos ⟨hq.1, hq.2.1⟩]
  · intro q hq
    simp only [mem_union, mem_offDiag, A, B, mem_filter, mem_univ, true_and] at hq ⊢
    tauto
  · intro q hq hq'
    simp only [mem_union, mem_offDiag, A, B, mem_filter, mem_univ, true_and] at hq hq'
    rw [if_neg (by tauto), if_neg (by tauto)]
    simp

lemma bip_free (k n : ℕ) (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).Free (bipGraph n (k - 1)) := by
  rintro ⟨f⟩
  set P : Fin n → Prop := fun v => (v : ℕ) < k - 1
  have step : ∀ j (hj : j + 1 < 2 * k), (P (f ⟨j, by omega⟩) ↔ ¬ P (f ⟨j + 1, hj⟩)) := by
    intro j hj
    have hadj : (cycleGraph (2 * k)).Adj ⟨j, by omega⟩ ⟨j + 1, hj⟩ :=
      pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    exact f.toHom.map_adj hadj
  have par : ∀ i (hi : i < k), (P (f ⟨2 * i, by omega⟩) ↔ P (f ⟨0, by omega⟩)) ∧
      (P (f ⟨2 * i + 1, by omega⟩) ↔ ¬ P (f ⟨0, by omega⟩)) := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨Iff.rfl, ?_⟩
      have s := step 0 (by omega)
      show P (f ⟨0 + 1, by omega⟩) ↔ ¬ P (f ⟨0, by omega⟩)
      tauto
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have s1 := step (2 * i + 1) (by omega)
      have s2 := step (2 * i + 2) (by omega)
      have e1 : (⟨2 * (i + 1), by omega⟩ : Fin (2 * k)) = ⟨2 * i + 1 + 1, by omega⟩ :=
        Fin.ext (by simp; ring)
      have e2 : (⟨2 * (i + 1) + 1, by omega⟩ : Fin (2 * k)) = ⟨2 * i + 2 + 1, by omega⟩ :=
        Fin.ext (by simp; ring)
      rw [e1, e2]
      constructor <;> tauto
  let g : Fin k → Fin n := fun i =>
    if P (f ⟨0, by omega⟩) then f ⟨2 * i, by omega⟩ else f ⟨2 * i + 1, by omega⟩
  have hle : #(univ : Finset (Fin k)) ≤ #(univ.filter (fun v : Fin n => (v : ℕ) < k - 1)) := by
    refine card_le_card_of_injOn g ?_ ?_
    · intro i _
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, g]
      split_ifs with h0
      · exact (par i i.2).1.mpr h0
      · exact (par i i.2).2.mpr h0
    · intro i _ j _ hij
      simp only [g] at hij
      split_ifs at hij
      · have := f.injective hij
        simp [Fin.ext_iff] at this
        exact Fin.ext this
      · have := f.injective hij
        simp [Fin.ext_iff] at this
        exact Fin.ext this
  rw [card_univ, Fintype.card_fin, Fin.card_filter_val_lt] at hle
  omega

end Bip

end EvenCycleC4Aux

open EvenCycleC4Aux in
theorem solution (k n : ℕ) (hk : 2 ≤ k) (hn : k - 1 ≤ n) :
    EvenCycleTuran.C4Count.CycleFree {2 * k} (EvenCycleTuran.C4Count.bipGraph n (k - 1)) ∧
      (EvenCycleTuran.C4Count.bipGraph n (k - 1)).copyCount (cycleGraph 4) =
        (k - 1).choose 2 * (n - (k - 1)).choose 2 := by
  refine ⟨?_, ?_⟩
  · intro a ha
    rw [Set.mem_singleton_iff] at ha
    subst ha
    exact bip_free k n hk
  · have h1 := labelled_eq (T := cycleGraph 4) (A := EvenCycleTuran.C4Count.bipGraph n (k - 1))
    rw [aut_c4, labelled_sum, bip_sum n (k - 1) hn] at h1
    have hc : ∀ c : ℕ, c * c - c = 2 * c.choose 2 := by
      intro c
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd,
        Nat.mul_sub_one]
    rw [hc, hc] at h1
    have : 8 * (EvenCycleTuran.C4Count.bipGraph n (k - 1)).copyCount (cycleGraph 4) =
        8 * ((k - 1).choose 2 * (n - (k - 1)).choose 2) := by rw [← h1]; ring
    omega
