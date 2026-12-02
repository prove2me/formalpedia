-- Prove2me | Definitions.hex_14.hex_5e.Def_HodgeComputerFPT_StrictGrowth
-- name    : HodgeComputerFPT_StrictGrowth
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:00:31.156328+00:00
-- url     : https://prove2.me/theorems/145e76ed-6586-5e4f-985b-8645d3f2dd46
-- title:
--   Asymmetric `(32, 16)` strict growth and non-split dichotomy
-- statement:
--   Proves that any pair of subspaces `W ≤ K^32 × K^16` and `W' ≤ L^32 × L^16`
--   sharing the 4-entry `rankProfile`, with `W` stable under forward maps
--   `B6 → B12` supported on `exponentEdge` and `W'` stable under reverse maps
--   `B12 → B6` supported on `exponentEdge`, must satisfy
--   `(W = ⊥ ∧ W' = ⊥) ∨ (W = ⊤ ∧ W' = ⊤)`.
--
--   The combinatorial core is a `decide`-verified 2-to-1 fiber partition
--   `(mu1, mu2, pi)` of `Fin 32` over `Fin 16` together with a third edge map
--   `tau : Fin 16 → Fin 32` whose composition `pi ∘ tau` is a single 16-cycle.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptStrictGrowth.lean

import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Finset.Max

/-!
# Asymmetric `(32, 16)` strict growth and non-split dichotomy

Proves that any pair of subspaces `W ≤ K^32 × K^16` and `W' ≤ L^32 × L^16`
sharing the 4-entry `rankProfile`, with `W` stable under forward maps
`B6 → B12` supported on `exponentEdge` and `W'` stable under reverse maps
`B12 → B6` supported on `exponentEdge`, must satisfy
`(W = ⊥ ∧ W' = ⊥) ∨ (W = ⊤ ∧ W' = ⊤)`.

The combinatorial core is a `decide`-verified 2-to-1 fiber partition
`(mu1, mu2, pi)` of `Fin 32` over `Fin 16` together with a third edge map
`tau : Fin 16 → Fin 32` whose composition `pi ∘ tau` is a single 16-cycle.
-/

set_option autoImplicit false
noncomputable section

namespace FptStrictGrowth

open FptMonomials
open scoped BigOperators

section OrderedMaps

variable {K I J D : Type*} [Field K] [Fintype I] [Fintype J]
  [LinearOrder I] [LinearOrder J] [Fintype D]

def Leads (x : I → K) (i : I) : Prop :=
  x i ≠ 0 ∧ ∀ j, i < j → x j = 0

private theorem exists_leading (x : I → K) (hx : x ≠ 0) : ∃ i, Leads x i := by
  classical
  let s : Finset I := Finset.univ.filter (fun i => x i ≠ 0)
  have hs : s.Nonempty := by
    by_contra hn
    apply hx
    funext i
    by_contra hi
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  refine ⟨s.max' hs, (Finset.mem_filter.mp (s.max'_mem hs)).2, ?_⟩
  intro j hj
  by_contra hn
  exact (not_le_of_gt hj) (s.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))

def pivots (W : Submodule K (I → K)) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ x : W, Leads x.val i)

theorem mem_pivots (W : Submodule K (I → K)) (i : I) :
    i ∈ pivots W ↔ ∃ x : W, Leads x.val i := by
  classical
  simp [pivots]

theorem card_pivots (W : Submodule K (I → K)) :
    (pivots W).card = Module.finrank K W := by
  classical
  let S := pivots W
  let r : W →ₗ[K] (S → K) :=
    { toFun := fun x i => x.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : Function.Injective r := by
    intro x y h
    by_contra hxy
    have hn : (x - y : W).val ≠ 0 := by
      intro hz
      apply hxy
      apply sub_eq_zero.mp
      apply Subtype.ext
      exact hz
    obtain ⟨i, hi⟩ := exists_leading _ hn
    have hm : i ∈ S := (mem_pivots W i).mpr ⟨x - y, hi⟩
    exact hi.1 (sub_eq_zero.mpr (congrFun h ⟨i, hm⟩))
  have upper := r.finrank_le_finrank_of_injective hr
  rw [Module.finrank_pi, Fintype.card_coe] at upper
  choose v hv using fun i : S => (mem_pivots W i.val).mp i.property
  have hind : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro t c hz i hi
    by_contra hn
    let u := t.filter (fun k => c k ≠ 0)
    have hu : u.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hn⟩⟩
    let k := u.max' hu
    have hk := Finset.mem_filter.mp (u.max'_mem hu)
    let e : W →ₗ[K] K := (LinearMap.proj k.val).comp W.subtype
    have he := congrArg e hz
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at he
    rw [Finset.sum_eq_single k] at he
    · exact (mul_ne_zero hk.2 (hv k).1) he
    · intro l hl hne
      by_cases hc : c l = 0
      · rw [hc, zero_mul]
      have hlk : l < k :=
        lt_of_le_of_ne (u.le_max' _ (Finset.mem_filter.mpr ⟨hl, hc⟩)) hne
      change c l * (v l).val k.val = 0
      rw [(hv l).2 _ hlk, mul_zero]
    · exact fun hn => (hn hk.1).elim
  have lower := hind.fintype_card_le_finrank
  rw [Fintype.card_coe] at lower
  exact le_antisymm lower upper

variable (M : D → Matrix J I K)

def Edge (i : I) (j : J) : Prop := ∃ m, M m j i ≠ 0

def neighbors (s : Finset I) : Finset J := by
  classical
  exact Finset.univ.filter (fun j => ∃ i ∈ s, Edge M i j)

omit [Fintype I] [LinearOrder I] [LinearOrder J] [Fintype D] in
theorem mem_neighbors (s : Finset I) (j : J) :
    j ∈ neighbors M s ↔ ∃ i ∈ s, Edge M i j := by
  classical
  simp [neighbors]

omit [Fintype J] [Fintype D] in
theorem leading_mulVec (m : D)
    (hcol : ∀ (i : I) (j j' : J), M m j i ≠ 0 → M m j' i ≠ 0 → j = j')
    (hord : ∀ (i i' : I) (j j' : J), i < i' → M m j i ≠ 0 → M m j' i' ≠ 0 → j < j')
    {x : I → K} {i : I} {j : J} (hx : Leads x i) (hij : M m j i ≠ 0) :
    Leads ((M m).mulVec x) j := by
  classical
  constructor
  · rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i]
    · exact mul_ne_zero hij hx.1
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have hm : M m j k = 0 := by
          by_contra hn
          exact (lt_irrefl j) (hord _ _ _ _ hlt hn hij)
        rw [hm, zero_mul]
      · rw [hx.2 k hgt, mul_zero]
    · simp
  · intro l hl
    change (∑ k, M m l k * x k) = 0
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_trichotomy k i with hk | rfl | hk
    · have hm : M m l k = 0 := by
        by_contra hn
        exact (not_lt_of_ge hl.le) (hord _ _ _ _ hk hn hij)
      rw [hm, zero_mul]
    · have hm : M m l k = 0 := by
        by_contra hn
        exact (ne_of_lt hl) (hcol _ _ _ hij hn)
      rw [hm, zero_mul]
    · rw [hx.2 _ hk, mul_zero]

omit [Fintype D] in
theorem neighbors_pivots_subset (W : Submodule K (I → K)) (V : Submodule K (J → K))
    (hcol : ∀ (m : D) (i : I) (j j' : J), M m j i ≠ 0 → M m j' i ≠ 0 → j = j')
    (hord : ∀ (m : D) (i i' : I) (j j' : J), i < i' →
      M m j i ≠ 0 → M m j' i' ≠ 0 → j < j')
    (hmap : ∀ (m : D) (x : I → K), x ∈ W → (M m).mulVec x ∈ V) :
    neighbors M (pivots W) ⊆ pivots V := by
  intro j hj
  obtain ⟨i, hi, m, hm⟩ := (mem_neighbors M _ _).mp hj
  obtain ⟨x, hx⟩ := (mem_pivots W i).mp hi
  exact (mem_pivots V j).mpr ⟨⟨_, hmap m x.val x.property⟩,
    leading_mulVec M m (hcol m) (hord m) hx hm⟩

end OrderedMaps

section AsymmetricWitness

/-- First injection `Fin 16 → Fin 32` of the 2-to-1 matching on `(B6, B12)`. -/
def mu1 : Fin 16 → Fin 32 :=
  ![6, 16, 1, 10, 0, 27, 5, 4, 15, 17, 9, 24, 22, 25, 28, 30]

/-- Second injection `Fin 16 → Fin 32`, disjoint from `mu1`. -/
def mu2 : Fin 16 → Fin 32 :=
  ![7, 3, 13, 2, 8, 12, 18, 20, 21, 14, 19, 11, 23, 26, 29, 31]

/-- Exact 2-to-1 fiber projection `Fin 32 → Fin 16`. -/
def pi : Fin 32 → Fin 16 :=
  ![4, 2, 3, 1, 7, 6, 0, 0, 4, 10, 3, 11, 5, 2, 9, 8,
    1, 9, 6, 10, 7, 8, 12, 12, 11, 13, 13, 5, 14, 14, 15, 15]

/-- Third edge map `Fin 16 → Fin 32` inducing a single 16-cycle `pi ∘ tau`. -/
def tau : Fin 16 → Fin 32 :=
  ![16, 1, 10, 12, 20, 18, 0, 17, 19, 15, 24, 25, 28, 22, 30, 6]

def cyc (j : Fin 16) : Fin 16 := pi (tau j)

theorem pi_mu1 : ∀ j : Fin 16, pi (mu1 j) = j := by decide
theorem pi_mu2 : ∀ j : Fin 16, pi (mu2 j) = j := by decide
theorem mu1_ne_mu2 : ∀ j : Fin 16, mu1 j ≠ mu2 j := by decide
theorem fiber_cover : ∀ i : Fin 32, i = mu1 (pi i) ∨ i = mu2 (pi i) := by decide

theorem mu1_injective : Function.Injective mu1 :=
  Function.LeftInverse.injective pi_mu1

theorem mu2_injective : Function.Injective mu2 :=
  Function.LeftInverse.injective pi_mu2

theorem mu1_disjoint_mu2 (j1 j2 : Fin 16) : mu1 j1 ≠ mu2 j2 := by
  intro h
  have hp : j1 = j2 := by simpa only [pi_mu1, pi_mu2] using congrArg pi h
  subst hp
  exact mu1_ne_mu2 j1 h

/-- Explicit edge labels in `Fin 36` witnessing `pi` and `tau` (fast `decide`). -/
def piEdge : Fin 32 → Fin 36 :=
  ![30, 25, 25, 16, 30, 28, 12, 11, 26, 29, 17, 28, 23, 13, 26, 24,
    2, 22, 17, 21, 16, 16, 20, 19, 15, 17, 16, 4, 14, 13, 7, 6]

def tauEdge : Fin 16 → Fin 36 :=
  ![1, 18, 16, 15, 12, 15, 31, 20, 18, 25, 14, 14, 12, 21, 6, 34]

theorem edge_pi_spec : ∀ i : Fin 32, exponentEdge (piEdge i) i (pi i) := by decide
theorem edge_tau_spec : ∀ j : Fin 16, exponentEdge (tauEdge j) (tau j) j := by decide

theorem edge_pi (i : Fin 32) : ∃ m : Fin 36, exponentEdge m i (pi i) :=
  ⟨piEdge i, edge_pi_spec i⟩

theorem edge_tau (j : Fin 16) : ∃ m : Fin 36, exponentEdge m (tau j) j :=
  ⟨tauEdge j, edge_tau_spec j⟩

theorem cyc_orbit_zero : ∀ j : Fin 16, ∃ n : Fin 16, cyc^[n.val] 0 = j := by decide
theorem cyc_loop : cyc^[16] 0 = 0 := by decide

theorem cyc_connected (i j : Fin 16) : ∃ n : ℕ, cyc^[n] i = j := by
  obtain ⟨a, ha⟩ := cyc_orbit_zero i
  obtain ⟨b, hb⟩ := cyc_orbit_zero j
  have hi : cyc^[16 - a.val] i = 0 := by
    rw [← ha, ← Function.iterate_add_apply, Nat.sub_add_cancel a.isLt.le]
    exact cyc_loop
  refine ⟨b.val + (16 - a.val), ?_⟩
  rw [Function.iterate_add_apply, hi]
  exact hb

theorem edge_col_unique_fwd (m : Fin 36) (i : Fin 32) (j j' : Fin 16)
    (h : exponentEdge m i j) (h' : exponentEdge m i j') : j = j' := by
  apply B12_injective
  funext k
  exact (h k).symm.trans (h' k)

theorem edge_col_unique_rev (m : Fin 36) (j : Fin 16) (i i' : Fin 32)
    (h : exponentEdge m i j) (h' : exponentEdge m i' j) : i = i' := by
  apply B6_injective
  funext k
  have h1 := h k
  have h2 := h' k
  omega

theorem edge_order_fwd (m : Fin 36) (i i' : Fin 32) (j j' : Fin 16) (hi : i < i')
    (h : exponentEdge m i j) (h' : exponentEdge m i' j') : j < j' := by
  have hlex : lexLt (B12 j) (B12 j') := by
    have he1 : B12 j = fun k => B6 i k + E36 m k := funext fun k => (h k).symm
    have he2 : B12 j' = fun k => B6 i' k + E36 m k := funext fun k => (h' k).symm
    rw [he1, he2]
    exact lexLt_add_right (B6_strictMono i i' hi)
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · exact hlt
  · exact (lexLt_irrefl _ hlex).elim
  · exact (lexLt_asymm hlex (B12_strictMono j' j hgt)).elim

theorem edge_order_rev (m : Fin 36) (j j' : Fin 16) (i i' : Fin 32) (hj : j < j')
    (h : exponentEdge m i j) (h' : exponentEdge m i' j') : i < i' := by
  rcases lt_trichotomy i i' with hlt | rfl | hgt
  · exact hlt
  · exact (hj.ne (edge_col_unique_fwd m i j j' h h')).elim
  · exact (hj.not_gt (edge_order_fwd m i' i j' j hgt h' h)).elim

end AsymmetricWitness

section AsymmetricGrowth

variable (K : Type*) [Field K]

/-- Forward `1/2`-growth: images of `U ≤ K^32` in `V ≤ K^16` satisfy `dim U ≤ 2 dim V`. -/
def ForwardHalfGrowth (F : Fin 36 → Matrix (Fin 16) (Fin 32) K) : Prop :=
  ∀ U : Submodule K (Fin 32 → K), ∀ V : Submodule K (Fin 16 → K),
    (∀ (m : Fin 36) (x : Fin 32 → K), x ∈ U → (F m).mulVec x ∈ V) →
    Module.finrank K U ≤ 2 * Module.finrank K V

/-- Reverse strict `2`-growth: images of `V ≤ K^16` in `U ≤ K^32` satisfy `2 dim V ≤ dim U`,
strictly for every nonempty proper subspace `0 < dim V < 16`. -/
def ReverseDoubleGrowth (G : Fin 36 → Matrix (Fin 32) (Fin 16) K) : Prop :=
  ∀ V : Submodule K (Fin 16 → K), ∀ U : Submodule K (Fin 32 → K),
    (∀ (m : Fin 36) (x : Fin 16 → K), x ∈ V → (G m).mulVec x ∈ U) →
    2 * Module.finrank K V ≤ Module.finrank K U ∧
      (0 < Module.finrank K V → Module.finrank K V < 16 →
        2 * Module.finrank K V < Module.finrank K U)

theorem weighted_forward_growth (F : Fin 36 → Matrix (Fin 16) (Fin 32) K)
    (hF : ∀ m i j, F m j i ≠ 0 ↔ exponentEdge m i j) :
    ForwardHalfGrowth K F := by
  classical
  intro U V hmap
  have hsub := neighbors_pivots_subset F U V
    (fun m i j j' a b => edge_col_unique_fwd m i j j' ((hF ..).mp a) ((hF ..).mp b))
    (fun m i i' j j' hi a b => edge_order_fwd m i i' j j' hi ((hF ..).mp a) ((hF ..).mp b))
    hmap
  let S := pivots U
  have hpi : S.image pi ⊆ neighbors F S := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨m, hm⟩ := edge_pi i
    exact (mem_neighbors F S (pi i)).mpr ⟨i, hi, m, (hF m i (pi i)).mpr hm⟩
  have hcov : S ⊆ (S.image pi).image mu1 ∪ (S.image pi).image mu2 := by
    intro i hi
    rcases fiber_cover i with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨pi i, Finset.mem_image_of_mem pi hi, h1.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pi i, Finset.mem_image_of_mem pi hi, h2.symm⟩)
  have hcard : S.card ≤ 2 * (S.image pi).card := by
    calc S.card
        ≤ ((S.image pi).image mu1 ∪ (S.image pi).image mu2).card := Finset.card_le_card hcov
      _ ≤ ((S.image pi).image mu1).card + ((S.image pi).image mu2).card := Finset.card_union_le _ _
      _ ≤ (S.image pi).card + (S.image pi).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * (S.image pi).card := by omega
  have hle : (S.image pi).card ≤ (pivots V).card := Finset.card_le_card (hpi.trans hsub)
  rw [← card_pivots U, ← card_pivots V]
  change S.card ≤ 2 * (pivots V).card
  omega

theorem weighted_reverse_growth (G : Fin 36 → Matrix (Fin 32) (Fin 16) K)
    (hG : ∀ m i j, G m i j ≠ 0 ↔ exponentEdge m i j) :
    ReverseDoubleGrowth K G := by
  classical
  intro V U hmap
  have hsub := neighbors_pivots_subset G V U
    (fun m j i i' a b => edge_col_unique_rev m j i i' ((hG ..).mp a) ((hG ..).mp b))
    (fun m j j' i i' hj a b => edge_order_rev m j j' i i' hj ((hG ..).mp a) ((hG ..).mp b))
    hmap
  let T := pivots V
  have hdisj : Disjoint (T.image mu1) (T.image mu2) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨j1, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j2, _, hEq⟩ := Finset.mem_image.mp h2
    exact mu1_disjoint_mu2 j1 j2 hEq.symm
  have hpair : T.image mu1 ∪ T.image mu2 ⊆ neighbors G T := by
    intro i hi
    rcases Finset.mem_union.mp hi with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨m, hm⟩ := edge_pi (mu1 j)
      rw [pi_mu1] at hm
      exact (mem_neighbors G T (mu1 j)).mpr ⟨j, hj, m, (hG m (mu1 j) j).mpr hm⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨m, hm⟩ := edge_pi (mu2 j)
      rw [pi_mu2] at hm
      exact (mem_neighbors G T (mu2 j)).mpr ⟨j, hj, m, (hG m (mu2 j) j).mpr hm⟩
  have hpair_card : (T.image mu1 ∪ T.image mu2).card = 2 * T.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ mu1_injective,
      Finset.card_image_of_injective _ mu2_injective]
    omega
  constructor
  · have h := Finset.card_le_card (hpair.trans hsub)
    rw [hpair_card, card_pivots V, card_pivots U] at h
    exact h
  · intro hpos hproper
    have hTpos : T.Nonempty := Finset.card_pos.mp (by rw [card_pivots V]; exact hpos)
    have hTne : T ≠ Finset.univ := by
      intro h
      have hc : T.card = 16 := by rw [h, Finset.card_univ, Fintype.card_fin]
      rw [card_pivots V] at hc
      omega
    have hstrict : 2 * T.card < (neighbors G T).card := by
      by_contra hn
      have heq : T.image mu1 ∪ T.image mu2 = neighbors G T :=
        Finset.eq_of_subset_of_card_le hpair (by rw [hpair_card]; omega)
      have hstep : ∀ j ∈ T, cyc j ∈ T := by
        intro j hj
        obtain ⟨m, hm⟩ := edge_tau j
        have hmem : tau j ∈ T.image mu1 ∪ T.image mu2 := by
          rw [heq]
          exact (mem_neighbors G T (tau j)).mpr ⟨j, hj, m, (hG m (tau j) j).mpr hm⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp h1
          have : cyc j = j' := by rw [cyc, ← he, pi_mu1]
          exact this ▸ hj'
        · obtain ⟨j', hj', he⟩ := Finset.mem_image.mp h2
          have : cyc j = j' := by rw [cyc, ← he, pi_mu2]
          exact this ▸ hj'
      obtain ⟨j0, hj0⟩ := hTpos
      have hclosed : ∀ n : ℕ, cyc^[n] j0 ∈ T := by
        intro n
        induction n with
        | zero => exact hj0
        | succ n ih =>
          rw [Function.iterate_succ_apply']
          exact hstep _ ih
      apply hTne
      apply Finset.eq_univ_of_forall
      intro j
      obtain ⟨n, hn⟩ := cyc_connected j0 j
      exact hn ▸ hclosed n
    have hle : (neighbors G T).card ≤ (pivots U).card := Finset.card_le_card hsub
    rw [card_pivots V] at hstrict
    rw [card_pivots U] at hle
    omega

end AsymmetricGrowth

section TotalSpace

variable (K : Type*) [Field K]

abbrev Upper := Fin 32 → K
abbrev Lower := Fin 16 → K
abbrev Total := Upper K × Lower K

abbrev upperProjection (W : Submodule K (Total K)) :=
  W.map (LinearMap.fst K (Upper K) (Lower K))

abbrev lowerProjection (W : Submodule K (Total K)) :=
  W.map (LinearMap.snd K (Upper K) (Lower K))

abbrev upperIntersection (W : Submodule K (Total K)) :=
  W.comap (LinearMap.inl K (Upper K) (Lower K))

abbrev lowerIntersection (W : Submodule K (Total K)) :=
  W.comap (LinearMap.inr K (Upper K) (Lower K))

/-- The 4-entry rank profile `(dim pr_6, dim pr_12, dim cap_6, dim cap_12)`. -/
def rankProfile (W : Submodule K (Total K)) : Fin 4 → ℕ :=
  ![Module.finrank K (upperProjection K W),
    Module.finrank K (lowerProjection K W),
    Module.finrank K (upperIntersection K W),
    Module.finrank K (lowerIntersection K W)]

private theorem projected_rank_add_intersection {A B : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    (W : Submodule K (Total K))
    (p : Total K →ₗ[K] A) (a : B →ₗ[K] Total K)
    (ha : Function.Injective a) (hk : LinearMap.ker p = LinearMap.range a) :
    Module.finrank K (W.map p) + Module.finrank K (W.comap a) = Module.finrank K W := by
  let pW := p.comp W.subtype
  have hp : LinearMap.range pW = W.map p := by
    dsimp only [pW]
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hs : (LinearMap.ker pW).map W.subtype = (W.comap a).map a := by
    dsimp only [pW]
    rw [LinearMap.ker_comp, Submodule.map_comap_eq, Submodule.map_comap_eq,
      Submodule.range_subtype, hk, inf_comm]
  have hker : Module.finrank K (LinearMap.ker pW) = Module.finrank K (W.comap a) := by
    calc Module.finrank K (LinearMap.ker pW)
        = Module.finrank K ((LinearMap.ker pW).map W.subtype) :=
          (Submodule.equivMapOfInjective W.subtype W.subtype_injective _).finrank_eq
      _ = Module.finrank K ((W.comap a).map a) :=
          congrArg (fun S : Submodule K (Total K) => Module.finrank K S) hs
      _ = Module.finrank K (W.comap a) :=
          (Submodule.equivMapOfInjective a ha _).finrank_eq.symm
  have h := pW.finrank_range_add_finrank_ker
  rw [hp, hker] at h
  exact h

theorem upper_rank_decomposition (W : Submodule K (Total K)) :
    Module.finrank K (upperProjection K W) + Module.finrank K (lowerIntersection K W) =
      Module.finrank K W :=
  projected_rank_add_intersection K W _ _ (LinearMap.inr_injective ..) (LinearMap.ker_fst ..)

theorem lower_rank_decomposition (W : Submodule K (Total K)) :
    Module.finrank K (lowerProjection K W) + Module.finrank K (upperIntersection K W) =
      Module.finrank K W :=
  projected_rank_add_intersection K W _ _ (LinearMap.inl_injective ..) (LinearMap.ker_snd ..)

theorem rankProfile_eq_of_projection_ranks {L : Type*} [Field L]
    (W : Submodule K (Total K)) (W' : Submodule L (Total L))
    (hd : Module.finrank K W = Module.finrank L W')
    (hu : Module.finrank K (upperProjection K W) = Module.finrank L (upperProjection L W'))
    (hl : Module.finrank K (lowerProjection K W) = Module.finrank L (lowerProjection L W')) :
    rankProfile K W = rankProfile L W' := by
  have hU := upper_rank_decomposition K W
  have hU' := upper_rank_decomposition L W'
  have hL := lower_rank_decomposition K W
  have hL' := lower_rank_decomposition L W'
  funext i
  fin_cases i
  · exact hu
  · exact hl
  · change Module.finrank K (upperIntersection K W) = Module.finrank L (upperIntersection L W')
    omega
  · change Module.finrank K (lowerIntersection K W) = Module.finrank L (lowerIntersection L W')
    omega

private theorem bot_of_projections (W : Submodule K (Total K))
    (hu : Module.finrank K (upperProjection K W) = 0)
    (hl : Module.finrank K (lowerProjection K W) = 0) : W = ⊥ := by
  have hU := Submodule.finrank_eq_zero.mp hu
  have hL := Submodule.finrank_eq_zero.mp hl
  apply W.eq_bot_iff.mpr
  intro x hx
  have u : x.1 ∈ upperProjection K W := ⟨x, hx, rfl⟩
  have l : x.2 ∈ lowerProjection K W := ⟨x, hx, rfl⟩
  exact Prod.ext (hU ▸ u : x.1 ∈ (⊥ : Submodule K (Upper K)))
    (hL ▸ l : x.2 ∈ (⊥ : Submodule K (Lower K)))

private theorem top_of_intersections (W : Submodule K (Total K))
    (hu : 32 ≤ Module.finrank K (upperIntersection K W))
    (hl : 16 ≤ Module.finrank K (lowerIntersection K W)) : W = ⊤ := by
  have hU : upperIntersection K W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _)
      (by simpa only [Upper, Module.finrank_pi, Fintype.card_fin] using hu)
  have hL : lowerIntersection K W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact le_antisymm (Submodule.finrank_le _)
      (by simpa only [Lower, Module.finrank_pi, Fintype.card_fin] using hl)
  apply top_unique
  rintro ⟨u, l⟩ _
  have a : u ∈ upperIntersection K W := hU ▸ Submodule.mem_top
  have b : l ∈ lowerIntersection K W := hL ▸ Submodule.mem_top
  change (u, (0 : Lower K)) ∈ W at a
  change ((0 : Upper K), l) ∈ W at b
  simpa using W.add_mem a b

/-- Asymmetric `(32, 16)` non-split dichotomy: forward `1/2`-growth over `K` and
reverse strict `2`-growth over `L` force any two invariant subspaces with matching
4-entry `rankProfile` to be both zero or both full. -/
theorem nonsplit_dichotomy {L : Type*} [Field L]
    {F : Fin 36 → Matrix (Fin 16) (Fin 32) K}
    {G : Fin 36 → Matrix (Fin 32) (Fin 16) L}
    (hF : ForwardHalfGrowth K F) (hG : ReverseDoubleGrowth L G)
    (W : Submodule K (Total K)) (W' : Submodule L (Total L))
    (forward_stable : ∀ m x, x ∈ W → ((0 : Upper K), (F m).mulVec x.1) ∈ W)
    (reverse_stable : ∀ m x, x ∈ W' → ((G m).mulVec x.2, (0 : Lower L)) ∈ W')
    (hr : rankProfile K W = rankProfile L W') :
    (W = ⊥ ∧ W' = ⊥) ∨ (W = ⊤ ∧ W' = ⊤) := by
  have pU : Module.finrank K (upperProjection K W) = Module.finrank L (upperProjection L W') :=
    congrFun hr 0
  have pL : Module.finrank K (lowerProjection K W) = Module.finrank L (lowerProjection L W') :=
    congrFun hr 1
  have iU : Module.finrank K (upperIntersection K W) = Module.finrank L (upperIntersection L W') :=
    congrFun hr 2
  have iL : Module.finrank K (lowerIntersection K W) = Module.finrank L (lowerIntersection L W') :=
    congrFun hr 3
  have hf : ∀ m x, x ∈ upperProjection K W → (F m).mulVec x ∈ lowerIntersection K W := by
    rintro m _ ⟨x, hx, rfl⟩
    exact forward_stable m x hx
  have hg : ∀ m x, x ∈ lowerProjection L W' → (G m).mulVec x ∈ upperIntersection L W' := by
    rintro m _ ⟨x, hx, rfl⟩
    exact reverse_stable m x hx
  have hli_le : Module.finrank K (lowerIntersection K W) ≤ Module.finrank K (lowerProjection K W) :=
    Submodule.finrank_mono fun x hx => ⟨(0, x), hx, rfl⟩
  have hui_le : Module.finrank L (upperIntersection L W') ≤ Module.finrank L (upperProjection L W') :=
    Submodule.finrank_mono fun x hx => ⟨(x, 0), hx, rfl⟩
  have hfwd : Module.finrank K (upperProjection K W) ≤ 2 * Module.finrank K (lowerIntersection K W) :=
    hF (upperProjection K W) (lowerIntersection K W) hf
  obtain ⟨hrev, hrev_strict⟩ := hG (lowerProjection L W') (upperIntersection L W') hg
  have hrev' : 2 * Module.finrank L (lowerProjection L W') ≤ Module.finrank L (upperIntersection L W') := hrev
  have hl_bound : Module.finrank L (lowerProjection L W') ≤ 16 := by
    simpa only [Lower, Module.finrank_pi, Fintype.card_fin] using
      Submodule.finrank_le (lowerProjection L W')
  have hu_bound : Module.finrank L (upperProjection L W') ≤ 32 := by
    simpa only [Upper, Module.finrank_pi, Fintype.card_fin] using
      Submodule.finrank_le (upperProjection L W')
  by_cases hzero : Module.finrank L (lowerProjection L W') = 0
  · left
    have hlp : Module.finrank K (lowerProjection K W) = 0 := pL.trans hzero
    have hup : Module.finrank K (upperProjection K W) = 0 := by omega
    exact ⟨bot_of_projections K W hup hlp,
      bot_of_projections L W' (pU.symm.trans hup) hzero⟩
  · by_cases hfull : Module.finrank L (lowerProjection L W') = 16
    · right
      have hui32 : 32 ≤ Module.finrank L (upperIntersection L W') := by omega
      have hup32 : Module.finrank K (upperProjection K W) = 32 := by omega
      have hli16 : 16 ≤ Module.finrank K (lowerIntersection K W) := by omega
      exact ⟨top_of_intersections K W (iU.symm ▸ hui32) hli16,
        top_of_intersections L W' hui32 (iL ▸ hli16)⟩
    · have hmid : Module.finrank L (lowerProjection L W') < 16 := by omega
      have hlt : 2 * Module.finrank L (lowerProjection L W') <
          Module.finrank L (upperIntersection L W') :=
        hrev_strict (Nat.pos_of_ne_zero hzero) hmid
      omega

end TotalSpace

section PaddedMatrices

/-- Equivalence between `Label → R` and `(Fin 32 → R) × (Fin 16 → R)`. -/
def totalEquiv (K : Type*) [Field K] : (Label → K) ≃ₗ[K] Total K where
  toFun v := (fun i => v (.inl i), fun j => v (.inr j))
  invFun x := Sum.elim x.1 x.2
  left_inv v := by
    funext s
    cases s <;> rfl
  right_inv x := by
    apply Prod.ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero-padded upper block of a `Label × s` matrix (keeps `Fin 32` rows, zeroes `Fin 16` rows). -/
def upperPadded {R s : Type*} [Zero R] (P : Matrix Label s R) : Matrix Label s R :=
  fun r j => match r with
    | .inl i => P (.inl i) j
    | .inr _ => 0

/-- Zero-padded lower block of a `Label × s` matrix (zeroes `Fin 32` rows, keeps `Fin 16` rows). -/
def lowerPadded {R s : Type*} [Zero R] (P : Matrix Label s R) : Matrix Label s R :=
  fun r j => match r with
    | .inl _ => 0
    | .inr i => P (.inr i) j

/-- Homogeneous 3-matrix family capturing `(total rank, upper proj rank, lower proj rank)`. -/
def rankProfileMatrices {R s : Type*} [Zero R] (P : Matrix Label s R) :
    Fin 3 → Matrix Label s R :=
  ![P, upperPadded P, lowerPadded P]

theorem rankProfileMatrices_map {R S s : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (P : Matrix Label s R) (i : Fin 3) :
    (rankProfileMatrices P i).map φ = rankProfileMatrices (P.map φ) i := by
  fin_cases i
  · rfl
  · ext r j; cases r <;> simp [rankProfileMatrices, upperPadded]
  · ext r j; cases r <;> simp [rankProfileMatrices, lowerPadded]

def subspace {K s : Type*} [Field K] [Fintype s] (P : Matrix Label s K) :
    Submodule K (Total K) :=
  (LinearMap.range P.mulVecLin).map (totalEquiv K).toLinearMap

theorem subspace_finrank {K s : Type*} [Field K] [Fintype s] (P : Matrix Label s K) :
    Module.finrank K (subspace P) = P.rank := by
  rw [subspace, (totalEquiv K).finrank_map_eq]
  rfl

theorem upperProjection_finrank {K s : Type*} [Field K] [Fintype s] (P : Matrix Label s K) :
    Module.finrank K (upperProjection K (subspace P)) = (upperPadded P).rank := by
  classical
  have hrange : (upperProjection K (subspace P)).map (LinearMap.inl K (Upper K) (Lower K)) =
      (LinearMap.range (upperPadded P).mulVecLin).map (totalEquiv K).toLinearMap := by
    ext x
    constructor
    · rintro ⟨u, ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(upperPadded P).mulVec c, ⟨c, rfl⟩, ?_⟩
      apply Prod.ext
      · funext i; change ∑ j, P (.inl i) j * c j = ∑ j, P (.inl i) j * c j; rfl
      · funext j; simp [totalEquiv, upperPadded, Matrix.mulVec, dotProduct]
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨fun i => (P.mulVec c) (.inl i), ⟨totalEquiv K (P.mulVec c), ⟨P.mulVec c, ⟨c, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      apply Prod.ext
      · funext i; rfl
      · funext j; simp [totalEquiv, upperPadded, Matrix.mulVec, dotProduct]
  calc Module.finrank K (upperProjection K (subspace P))
      = Module.finrank K ((upperProjection K (subspace P)).map
          (LinearMap.inl K (Upper K) (Lower K))) :=
        (Submodule.equivMapOfInjective _ (LinearMap.inl_injective ..) _).finrank_eq
    _ = Module.finrank K ((LinearMap.range (upperPadded P).mulVecLin).map
          (totalEquiv K).toLinearMap) :=
        congrArg (fun U : Submodule K (Total K) => Module.finrank K U) hrange
    _ = (upperPadded P).rank := (totalEquiv K).finrank_map_eq _

theorem lowerProjection_finrank {K s : Type*} [Field K] [Fintype s] (P : Matrix Label s K) :
    Module.finrank K (lowerProjection K (subspace P)) = (lowerPadded P).rank := by
  classical
  have hrange : (lowerProjection K (subspace P)).map (LinearMap.inr K (Upper K) (Lower K)) =
      (LinearMap.range (lowerPadded P).mulVecLin).map (totalEquiv K).toLinearMap := by
    ext x
    constructor
    · rintro ⟨l, ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(lowerPadded P).mulVec c, ⟨c, rfl⟩, ?_⟩
      apply Prod.ext
      · funext i; simp [totalEquiv, lowerPadded, Matrix.mulVec, dotProduct]
      · funext j; change ∑ k, P (.inr j) k * c k = ∑ k, P (.inr j) k * c k; rfl
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨fun j => (P.mulVec c) (.inr j), ⟨totalEquiv K (P.mulVec c), ⟨P.mulVec c, ⟨c, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      apply Prod.ext
      · funext i; simp [totalEquiv, lowerPadded, Matrix.mulVec, dotProduct]
      · funext j; rfl
  calc Module.finrank K (lowerProjection K (subspace P))
      = Module.finrank K ((lowerProjection K (subspace P)).map
          (LinearMap.inr K (Upper K) (Lower K))) :=
        (Submodule.equivMapOfInjective _ (LinearMap.inr_injective ..) _).finrank_eq
    _ = Module.finrank K ((LinearMap.range (lowerPadded P).mulVecLin).map
          (totalEquiv K).toLinearMap) :=
        congrArg (fun U : Submodule K (Total K) => Module.finrank K U) hrange
    _ = (lowerPadded P).rank := (totalEquiv K).finrank_map_eq _

theorem rankProfile_eq_of_matrix_ranks {K L s t : Type*} [Field K] [Field L]
    [Fintype s] [Fintype t]
    (P : Matrix Label s K) (Q : Matrix Label t L)
    (h : ∀ i : Fin 3, (rankProfileMatrices P i).rank = (rankProfileMatrices Q i).rank) :
    rankProfile K (subspace P) = rankProfile L (subspace Q) := by
  apply rankProfile_eq_of_projection_ranks K (subspace P) (subspace Q)
  · rw [subspace_finrank, subspace_finrank]
    simpa [rankProfileMatrices] using h 0
  · rw [upperProjection_finrank, upperProjection_finrank]
    simpa [rankProfileMatrices] using h 1
  · rw [lowerProjection_finrank, lowerProjection_finrank]
    simpa [rankProfileMatrices] using h 2

theorem rankProfile_specializations_eq {R K L s : Type*}
    [CommRing R] [Field K] [Field L] [Fintype s]
    (P : Matrix Label s R) (ρ : R →+* K) (τ : R →+* L)
    (h : ∀ i : Fin 3, ((rankProfileMatrices P i).map ρ).rank =
      ((rankProfileMatrices P i).map τ).rank) :
    rankProfile K (subspace (P.map ρ)) = rankProfile L (subspace (P.map τ)) := by
  apply rankProfile_eq_of_matrix_ranks
  intro i
  rw [← rankProfileMatrices_map, ← rankProfileMatrices_map]
  exact h i

end PaddedMatrices

end FptStrictGrowth


