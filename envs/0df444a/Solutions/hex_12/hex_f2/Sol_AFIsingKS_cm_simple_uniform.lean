-- Prove2me | solution 1 for AFIsingKS.cm_simple_uniform
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-11-28T20:01:56.180056+00:00
-- url     : https://prove2.me/submissions/83db4685-7071-4ed5-a598-89a3a75f5a79

import Mathlib
import Definitions.hex_e2.hex_53.Def_PottsRapidMixing_Ensemble
import Definitions.hex_5b.hex_59.Def_AFIsingKS_toGraph

open scoped Classical
open Set Filter Topology

namespace CmSimpleUniformProof

open AFIsingKS

variable {n d : ℕ}

/-- Adjacency in the contracted graph: some socket of `u` is matched into the cloud of `v`. -/
lemma toGraph_adj (M : Matching n d) (u v : Fin n) :
    (toGraph M).Adj u v ↔ u ≠ v ∧ ∃ x : Fin n × Fin d, x.1 = u ∧ (M.1 x).1 = v := by
  unfold toGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, h | ⟨x, hx, hxu⟩⟩
    · exact ⟨huv, h⟩
    · refine ⟨huv, M.1 x, hxu, ?_⟩
      rw [M.2.1 x]
      exact hx
  · rintro ⟨huv, h⟩
    exact ⟨huv, Or.inl h⟩

/-- The contraction of a simple pairing is `d`-regular. -/
lemma regular_of_simple (M : Matching n d) (hM : IsSimpleM M) :
    (toGraph M).IsRegularOfDegree d := by
  intro v
  have key : ∀ i : Fin d, (M.1 (v, i)).1 ∈ (toGraph M).neighborSet v := fun i =>
    (toGraph_adj M v _).2 ⟨fun h => hM.1 (v, i) h.symm, (v, i), rfl, rfl⟩
  have hbij : Function.Bijective
      (fun i : Fin d => (⟨_, key i⟩ : (toGraph M).neighborSet v)) := by
    constructor
    · intro i j hij
      exact congrArg Prod.snd (hM.2 (v, i) (v, j) rfl (congrArg Subtype.val hij))
    · rintro ⟨u, hu⟩
      obtain ⟨-, ⟨a, i⟩, ha, hiu⟩ := (toGraph_adj M v u).1 hu
      simp only at ha
      subst ha
      exact ⟨i, Subtype.ext hiu⟩
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_eq_nat_card,
    ← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

section Labels

variable (G : SimpleGraph (Fin n))

lemma lab_mem (M : Matching n d) (hM : IsSimpleM M ∧ toGraph M = G) (v : Fin n) (i : Fin d) :
    (M.1 (v, i)).1 ∈ G.neighborSet v := by
  rw [← hM.2]
  exact (toGraph_adj M v _).2 ⟨fun h => hM.1.1 (v, i) h.symm, (v, i), rfl, rfl⟩

lemma lab_bij (M : Matching n d) (hM : IsSimpleM M ∧ toGraph M = G) (v : Fin n) :
    Function.Bijective (fun i : Fin d => (⟨_, lab_mem G M hM v i⟩ : G.neighborSet v)) := by
  constructor
  · intro i j hij
    exact congrArg Prod.snd (hM.1.2 (v, i) (v, j) rfl (congrArg Subtype.val hij))
  · rintro ⟨u, hu⟩
    have hu' : (toGraph M).Adj v u := by
      rw [hM.2]
      exact hu
    obtain ⟨-, ⟨a, i⟩, ha, hiu⟩ := (toGraph_adj M v u).1 hu'
    simp only at ha
    subst ha
    exact ⟨i, Subtype.ext hiu⟩

/-- A simple pairing contracting to `G` labels the neighbours of each vertex by its sockets. -/
noncomputable def lab (M : Matching n d) (hM : IsSimpleM M ∧ toGraph M = G) (v : Fin n) :
    Fin d ≃ G.neighborSet v :=
  Equiv.ofBijective _ (lab_bij G M hM v)

/-- The socket of `u` whose label is the neighbour `v`. -/
noncomputable def back (σ : ∀ v, Fin d ≃ G.neighborSet v) (u v : Fin n) (h : G.Adj u v) :
    Fin d :=
  (σ u).symm ⟨v, (G.mem_neighborSet u v).2 h⟩

lemma back_congr (σ : ∀ v, Fin d ≃ G.neighborSet v) {u u' v : Fin n} (hu : u = u')
    (h : G.Adj u v) (h' : G.Adj u' v) : back G σ u v h = back G σ u' v h' := by
  subst hu
  rfl

lemma adjOf (σ : ∀ v, Fin d ≃ G.neighborSet v) (v : Fin n) (i : Fin d) :
    G.Adj v (σ v i) :=
  (G.mem_neighborSet _ _).1 (σ v i).2

/-- Labelings of all neighbourhoods give back a pairing: socket `(v, i)` is matched to the socket
of its labelled neighbour `u = σ v i` that is labelled `v`. -/
noncomputable def fwd (σ : ∀ v, Fin d ≃ G.neighborSet v) (x : Fin n × Fin d) : Fin n × Fin d :=
  ((σ x.1 x.2 : Fin n), back G σ (σ x.1 x.2 : Fin n) x.1 (adjOf G σ x.1 x.2).symm)

lemma fwd_fwd (σ : ∀ v, Fin d ≃ G.neighborSet v) : Function.Involutive (fwd G σ) := by
  rintro ⟨v, i⟩
  have h1 : (σ (σ v i : Fin n) (back G σ (σ v i : Fin n) v (adjOf G σ v i).symm) : Fin n) = v := by
    unfold back
    rw [Equiv.apply_symm_apply]
  refine Prod.ext h1 ?_
  show back G σ (σ (σ v i : Fin n) (back G σ (σ v i : Fin n) v (adjOf G σ v i).symm) : Fin n)
      (σ v i : Fin n)
      (adjOf G σ (σ v i : Fin n) (back G σ (σ v i : Fin n) v (adjOf G σ v i).symm)).symm = i
  rw [back_congr G σ h1 _ (adjOf G σ v i)]
  unfold back
  rw [Equiv.symm_apply_eq]

lemma fwd_ne (σ : ∀ v, Fin d ≃ G.neighborSet v) (x : Fin n × Fin d) : fwd G σ x ≠ x :=
  fun h => G.ne_of_adj (adjOf G σ x.1 x.2) (congrArg Prod.fst h).symm

noncomputable def mk (σ : ∀ v, Fin d ≃ G.neighborSet v) : Matching n d :=
  ⟨(fwd_fwd G σ).toPerm (fwd G σ), fwd_fwd G σ, fwd_ne G σ⟩

lemma mk_simple (σ : ∀ v, Fin d ≃ G.neighborSet v) : IsSimpleM (mk G σ) := by
  refine ⟨fun x h => G.ne_of_adj (adjOf G σ x.1 x.2) h.symm, fun x y hxy h => ?_⟩
  obtain ⟨v, i⟩ := x
  obtain ⟨w, j⟩ := y
  simp only at hxy
  subst hxy
  have h' : σ v i = σ v j := Subtype.ext h
  rw [(σ v).injective h']

lemma mk_toGraph (σ : ∀ v, Fin d ≃ G.neighborSet v) : toGraph (mk G σ) = G := by
  ext a b
  rw [toGraph_adj]
  constructor
  · rintro ⟨-, ⟨v, i⟩, hv, hb⟩
    simp only at hv
    subst hv
    rw [← hb]
    exact adjOf G σ v i
  · intro h
    refine ⟨G.ne_of_adj h, (a, (σ a).symm ⟨b, (G.mem_neighborSet _ _).2 h⟩), rfl, ?_⟩
    show ((σ a ((σ a).symm ⟨b, _⟩) : G.neighborSet a) : Fin n) = b
    rw [Equiv.apply_symm_apply]

/-- Simple pairings contracting to `G` correspond to labelings of all neighbourhoods. -/
noncomputable def equivLab :
    {M : Matching n d // IsSimpleM M ∧ toGraph M = G} ≃ (∀ v, Fin d ≃ G.neighborSet v) where
  toFun M := lab G M.1 M.2
  invFun σ := ⟨mk G σ, mk_simple G σ, mk_toGraph G σ⟩
  left_inv M := by
    obtain ⟨M, hM⟩ := M
    apply Subtype.ext
    apply OAI.MatchingSmoothing.Pairing.ext
    rintro ⟨v, i⟩
    show fwd G (lab G M hM) (v, i) = M.1 (v, i)
    refine Prod.ext rfl ?_
    show (lab G M hM _).symm ⟨v, _⟩ = (M.1 (v, i)).2
    rw [Equiv.symm_apply_eq]
    apply Subtype.ext
    show v = (M.1 ((M.1 (v, i)).1, (M.1 (v, i)).2)).1
    rw [Prod.mk.eta, M.2.1 (v, i)]
  right_inv σ := by
    funext v
    apply Equiv.ext
    intro i
    apply Subtype.ext
    rfl

end Labels

end CmSimpleUniformProof

open AFIsingKS

theorem solution (n d : ℕ) :
    (∀ M : Matching n d, IsSimpleM M → (toGraph M).IsRegularOfDegree d) ∧
    ∀ G ∈ PottsRapidMixing.regularGraphs n d,
      (Finset.univ.filter (fun M : Matching n d => IsSimpleM M ∧ toGraph M = G)).card =
        d.factorial ^ n := by
  refine ⟨fun M hM => CmSimpleUniformProof.regular_of_simple M hM, fun G hG => ?_⟩
  have hreg : G.IsRegularOfDegree d := (Finset.mem_filter.1 hG).2
  have hv : ∀ v : Fin n, Nat.card (Fin d ≃ G.neighborSet v) = d.factorial := by
    intro v
    have hcard : Fintype.card (G.neighborSet v) = d := by
      have h := hreg v
      rw [← SimpleGraph.card_neighborSet_eq_degree] at h
      convert h
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl (Fin d)) (Fintype.equivFinOfCardEq hcard)),
      Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card,
    Nat.card_congr (CmSimpleUniformProof.equivLab G), Nat.card_pi]
  simp only [hv, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
