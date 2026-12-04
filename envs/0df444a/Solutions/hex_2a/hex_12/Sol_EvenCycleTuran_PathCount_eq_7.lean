-- Prove2me | solution 1 for EvenCycleTuran.PathCount.eq_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:27:03.853314+00:00
-- url     : https://prove2.me/submissions/ad427cbe-5100-42f4-916b-1ad2c1f23695

import Mathlib
import Definitions.hex_09.hex_49.Def_EvenCycleTuran_PathCount_Setting

open Finset SimpleGraph

namespace EvenCycleEq7Aux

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

end EvenCycleEq7Aux

namespace EvenCycleEq7Aux

/-- The reversal automorphism of the path graph. -/
def revIso (l : ℕ) : pathGraph l ≃g pathGraph l where
  toEquiv := Fin.revPerm
  map_rel_iff' := by
    intro a b
    simp only [Fin.revPerm_apply, pathGraph_adj, Fin.val_rev]
    omega

instance finiteAut (l : ℕ) : Finite (pathGraph l ≃g pathGraph l) :=
  Finite.of_injective (fun e : pathGraph l ≃g pathGraph l => e.toEquiv)
    (fun _ _ h => RelIso.ext fun x => congrArg (fun g => g x) h)

lemma two_le_aut (l : ℕ) (hl : 2 ≤ l) : 2 ≤ Nat.card (pathGraph l ≃g pathGraph l) := by
  have : Nontrivial (pathGraph l ≃g pathGraph l) := by
    refine ⟨⟨RelIso.refl _, revIso l, fun h => ?_⟩⟩
    have := congrArg (fun e : pathGraph l ≃g pathGraph l => (e ⟨0, by omega⟩ : Fin l).val) h
    simp [revIso, Fin.val_rev] at this
    omega
  exact Finite.one_lt_card_iff_nontrivial.mpr this

variable {V : Type*} (G : SimpleGraph V)

/-- The walk `g 0, g 1, …, g m`. -/
def walkOf (g : ℕ → V) (M : ℕ) (hg : ∀ i < M, G.Adj (g i) (g (i + 1))) :
    (m : ℕ) → m ≤ M → G.Walk (g 0) (g m)
  | 0, _ => Walk.nil
  | m + 1, hm => (walkOf g M hg m (by omega)).concat (hg m (by omega))

lemma walkOf_length (g : ℕ → V) (M : ℕ) (hg : ∀ i < M, G.Adj (g i) (g (i + 1))) (m : ℕ)
    (hm : m ≤ M) : (walkOf G g M hg m hm).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [walkOf, ih]

lemma walkOf_support (g : ℕ → V) (M : ℕ) (hg : ∀ i < M, G.Adj (g i) (g (i + 1))) (m : ℕ)
    (hm : m ≤ M) : (walkOf G g M hg m hm).support = (List.range (m + 1)).map g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walkOf, Walk.support_concat, ih]
    simp [List.range_succ]

end EvenCycleEq7Aux

open EvenCycleEq7Aux in
theorem solution (n l : ℕ) (hl : 2 ≤ l) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    2 * G.copyCount (SimpleGraph.pathGraph l) ≤
      ∑ i : Fin n, ∑ j : Fin n, ((G.adjMatrix ℕ) ^ (l - 1)) i j := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hlab := labelled_eq (T := pathGraph (m + 1)) (A := G)
  have h2 := two_le_aut (m + 1) hl
  have hle : 2 * G.copyCount (pathGraph (m + 1)) ≤ G.labelledCopyCount (pathGraph (m + 1)) := by
    rw [hlab]; exact Nat.mul_le_mul_right _ h2
  refine hle.trans ?_
  -- the walk traced by a labelled copy
  let g : Copy (pathGraph (m + 1)) G → ℕ → Fin n := fun f i => f ⟨min i m, by omega⟩
  have hg : ∀ f, ∀ i < m, G.Adj (g f i) (g f (i + 1)) := by
    intro f i hi
    apply f.toHom.map_adj
    rw [pathGraph_adj]; simp only; omega
  let S := Σ x : Fin n × Fin n, {p : G.Walk x.1 x.2 // p.length = m}
  let Φ : Copy (pathGraph (m + 1)) G → S := fun f =>
    ⟨(g f 0, g f m), walkOf G (g f) m (hg f) m le_rfl, walkOf_length _ _ _ _ _ _⟩
  have hΦ : Function.Injective Φ := by
    intro f f' h
    have := congrArg (fun s : S => s.2.1.support) h
    simp only [Φ, walkOf_support] at this
    ext ⟨i, hi⟩
    have hi' := (List.map_inj_left.mp this) i (List.mem_range.mpr hi)
    exact congrArg Fin.val (by simpa [g, Nat.min_eq_left (show i ≤ m by omega)] using hi')
  calc G.labelledCopyCount (pathGraph (m + 1)) = Fintype.card (Copy (pathGraph (m + 1)) G) := by
        rw [labelledCopyCount]; convert rfl
    _ ≤ Fintype.card S := Fintype.card_le_of_injective Φ hΦ
    _ = _ := by
        rw [Fintype.card_sigma, Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [adjMatrix_pow_apply_eq_card_walk]
        rfl
