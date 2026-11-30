-- Prove2me | solution 1 for CubicP3Partition.R03SP01GlueFiniteP3Factors
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-09-17T09:58:40.212069+00:00
-- url     : https://prove2.me/submissions/b99a8ce3-3399-4d86-a33e-90a2c0a0f246

import Definitions.hex_f9.hex_70.Def_cubic_p3_partition_models
import Definitions.hex_d3.hex_d5.Def_r03_defs_eb25b3c47b_r03_sp01_divisible_cycle_bridge_candidate_v1

namespace CubicP3Partition

universe u

noncomputable section

set_option maxHeartbeats 1000000

/-- Bridge the canonical noncomputable degree to Mathlib's finite graph degree. -/
lemma R03SP01DegreeEqSimpleGraphDegree {X : Type u} [Fintype X]
    (H : SimpleGraph X) (x : X) [DecidableRel H.Adj] :
    CubicP3Partition.degree H x = H.degree x := by
  rw [CubicP3Partition.degree]
  rw [← H.card_neighborSet_eq_degree x]
  exact Nat.card_eq_fintype_card

/--
Candidate conditional bridge for the strengthened 2-factor route.
A connected 2-factor is a single finite cycle; if its order is divisible by
three, consecutive triples on that cycle form a non-induced P3-factor of the
ambient graph.  This is not the multi-component `HasDivisibleTwoFactor`
implication and does not assert the root theorem.
-/
theorem R03SP01ConnectedTwoFactorP3Factor
    {V : Type u} [Fintype V]
    (G F : SimpleGraph V)
    (hTF : TwoFactor G F)
    (hconn : F.Connected)
    (hdiv : 3 ∣ Fintype.card V) :
    Nonempty (P3Factor G) := by
  classical
  have hFcycles : F.IsCycles := by
    intro v hv
    change Nat.card {w : V // F.Adj v w} = 2
    exact hTF.2 v
  obtain ⟨v⟩ := hconn.nonempty
  let c : F.ConnectedComponent := F.connectedComponentMk v
  have hv : v ∈ c.supp := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hvne : (F.neighborSet v).Nonempty := by
    have hcard : (F.neighborSet v).ncard = 2 := by
      change Nat.card {w : V // F.Adj v w} = 2
      exact hTF.2 v
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨p, hp, hpverts⟩ :=
    hFcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := c) hv hvne
  have hc_univ : c.supp = Set.univ := by
    ext w
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    simp only [Set.mem_univ, iff_true]
    exact (SimpleGraph.ConnectedComponent.sound (hconn v w)).symm
  have hpverts_univ : p.toSubgraph.verts = Set.univ := hpverts.trans hc_univ
  have hsupport : p.support.toFinset = (Finset.univ : Finset V) := by
    ext w
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    rw [← p.mem_verts_toSubgraph, hpverts_univ]
    simp
  have htail_first : v ∈ p.support.tail := by
    exact p.end_mem_tail_support hp.not_nil
  have hsupport_card : p.support.toFinset.card = p.length := by
    calc
      p.support.toFinset.card = p.support.tail.toFinset.card := by
        apply congrArg Finset.card
        apply Finset.ext
        intro x
        simp only [List.mem_toFinset]
        rw [p.mem_support_iff]
        constructor
        · intro hx
          cases hx with
          | inl hx => simpa [hx] using htail_first
          | inr hx => exact hx
        · intro hx
          exact Or.inr hx
      _ = p.support.tail.length := List.toFinset_card_of_nodup hp.support_nodup
      _ = p.length := by simp [p.length_support]
  have hplen : p.length = Fintype.card V := by
    calc
      p.length = p.support.toFinset.card := hsupport_card.symm
      _ = (Finset.univ : Finset V).card := by rw [hsupport]
      _ = Fintype.card V := Finset.card_univ
  obtain ⟨k, hk⟩ := hdiv
  have hlen : p.length = k * 3 := by
    calc
      p.length = Fintype.card V := hplen
      _ = 3 * k := hk
      _ = k * 3 := Nat.mul_comm _ _
  have hham : p.IsHamiltonianCycle :=
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hp, hplen⟩
  have htail_len : p.tail.support.length = k * 3 := by
    calc
      p.tail.support.length = Fintype.card V := hham.isHamiltonian_tail.length_support
      _ = 3 * k := hk
      _ = k * 3 := Nat.mul_comm _ _
  refine ⟨{
    blockCount := k
    place := finProdFinEquiv.trans ((finCongr htail_len.symm).trans hham.isHamiltonian_tail.getVertEquiv)
    edge01 := ?_
    edge12 := ?_
  }⟩
  · intro i
    have hi : 3 * (i : Nat) < p.tail.length := by
      rw [hham.isHamiltonian_tail.length_eq, hk]
      omega
    have hadj := p.tail.adj_getVert_succ hi
    simpa [finProdFinEquiv, finCongr,
      SimpleGraph.Walk.IsHamiltonian.getVertEquiv, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hTF.1 hadj
  · intro i
    have hi : 1 + 3 * (i : Nat) < p.tail.length := by
      rw [hham.isHamiltonian_tail.length_eq, hk]
      omega
    have hadj := p.tail.adj_getVert_succ hi
    have hidx : 1 + 3 * (i : Nat) + 1 = 2 + 3 * (i : Nat) := by
      omega
    have hadj' : F.Adj (p.tail.getVert (1 + 3 * (i : Nat)))
        (p.tail.getVert (2 + 3 * (i : Nat))) := by
      rw [← hidx]
      exact hadj
    simpa [finProdFinEquiv, finCongr,
      SimpleGraph.Walk.IsHamiltonian.getVertEquiv, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hTF.1 hadj'

end
end CubicP3Partition

open CubicP3Partition
universe u
theorem solution
    {I : Type u} [Fintype I] {V : Type u} [Fintype V]
    (G : SimpleGraph V) (k : I → Nat)
    (place : (Σ i : I, Fin (k i) × Fin 3) ≃ V)
    (edge01 : ∀ (i : I) (j : Fin (k i)),
      G.Adj (place ⟨i, (j, 0)⟩) (place ⟨i, (j, 1)⟩))
    (edge12 : ∀ (i : I) (j : Fin (k i)),
      G.Adj (place ⟨i, (j, 1)⟩) (place ⟨i, (j, 2)⟩)) :
    Nonempty (P3Factor G) := by
  classical
  let J := Σ i : I, Fin (k i)
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let eBlock : (Fin (Fintype.card J) × Fin 3) ≃
      (Σ i : I, Fin (k i) × Fin 3) :=
    ((eJ.symm.prodCongr (Equiv.refl (Fin 3))).trans
      (R03SP01SigmaProdEquiv k))
  let globalPlace : (Fin (Fintype.card J) × Fin 3) ≃ V := eBlock.trans place
  refine ⟨{
    blockCount := Fintype.card J
    place := globalPlace
    edge01 := ?_
    edge12 := ?_
  }⟩
  · intro b
    generalize hb : eJ.symm b = z
    obtain ⟨i, j⟩ := z
    simpa [globalPlace, eBlock, R03SP01SigmaProdEquiv, hb] using edge01 i j
  · intro b
    generalize hb : eJ.symm b = z
    obtain ⟨i, j⟩ := z
    simpa [globalPlace, eBlock, R03SP01SigmaProdEquiv, hb] using edge12 i j
