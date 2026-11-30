-- Prove2me | solution 1 for AlonTarsi.card_le_two_mul_card_verts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:37:12.564129+00:00
-- url     : https://prove2.me/submissions/8b2f3ee1-26c6-469b-b29d-4decd919c840

module
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Definitions.hex_b9.hex_22.Def_AlonTarsiLib_PlanarSparse
public import Theorems.hex_f8.hex_94.Thm_AlonTarsi_isPlanar_of_le
public import Theorems.hex_07.hex_40.Thm_AlonTarsi_card_edgeSet_le_of_isPlanar_bipartite
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
open AlonTarsi
variable {V : Type*}
namespace AlonTarsi
theorem _root_.solution [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hP : IsPlanar G) (side : V → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v) :
    ∀ s : Finset (Sym2 V), (∀ e ∈ s, e ∈ G.edgeSet) → #s ≤ 2 * #{v | ∃ e ∈ s, v ∈ e} := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  intro hs
  by_cases h1 : ∃ v, ∃ e ∈ s, ∀ e' ∈ s, v ∈ e' ↔ e' = e
  · obtain ⟨v, e, he, hu⟩ := h1
    have hve : v ∈ e := (hu e he).2 rfl
    have ih' := ih (s.erase e) (Finset.erase_ssubset he)
      (fun e' he' => hs e' (Finset.mem_of_mem_erase he'))
    have hsub : ({w | ∃ e' ∈ s.erase e, w ∈ e'} : Finset V) ⊆
        ({w | ∃ e' ∈ s, w ∈ e'} : Finset V).erase v := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and, mem_erase] at hw ⊢
      obtain ⟨e', ⟨hne, he'⟩, hw⟩ := hw
      refine ⟨?_, e', he', hw⟩
      rintro rfl
      exact hne ((hu e' he').1 hw)
    have hvmem : v ∈ ({w | ∃ e' ∈ s, w ∈ e'} : Finset V) := by
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨e, he, hve⟩
    have c1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvmem] at c1
    rw [Finset.card_erase_of_mem he] at ih'
    have hpos : 0 < #s := Finset.card_pos.2 ⟨e, he⟩
    have hpos2 : 0 < #({w | ∃ e' ∈ s, w ∈ e'} : Finset V) := Finset.card_pos.2 ⟨v, hvmem⟩
    omega
  · have h1' : ∀ v e, e ∈ s → v ∈ e → ∃ e' ∈ s, v ∈ e' ∧ e' ≠ e := by
      intro v e he hve
      by_contra hc
      exact h1 ⟨v, e, he, fun e' he' => ⟨fun hv => by_contra fun hne => hc ⟨e', he', hv, hne⟩,
        fun h => h ▸ hve⟩⟩
    classical
    let H := SimpleGraph.fromEdgeSet (s : Set (Sym2 V))
    have hHG : H ≤ G := fun u w huw => by
      rw [SimpleGraph.fromEdgeSet_adj] at huw
      exact hs _ huw.1
    have hdeg : ∀ v u, H.Adj v u → 2 ≤ Nat.card {w // H.Adj v w} := by
      intro v u hvu
      rw [SimpleGraph.fromEdgeSet_adj] at hvu
      obtain ⟨e', he', hve', hne⟩ := h1' v _ hvu.1 (Sym2.mem_mk_left v u)
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hve'
      have hvw : G.Adj v w := hs _ he'
      have hHvw : H.Adj v w := (SimpleGraph.fromEdgeSet_adj _).2 ⟨he', hvw.ne⟩
      have hHvu : H.Adj v u := (SimpleGraph.fromEdgeSet_adj _).2 hvu
      have hwu : (⟨w, hHvw⟩ : {w // H.Adj v w}) ≠ ⟨u, hHvu⟩ := by
        intro h
        apply hne
        rw [show w = u from congrArg Subtype.val h]
      have := Finite.one_lt_card_iff_nontrivial.2 (nontrivial_of_ne _ _ hwu)
      omega
    have key := card_edgeSet_le_of_isPlanar_bipartite (isPlanar_of_le hP hHG) side
      (fun u v huv => hside u v (hHG huv)) hdeg
    have hEset : H.edgeSet = (s : Set (Sym2 V)) := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Set.mem_sdiff, Finset.mem_coe, and_iff_left_iff_imp]
      intro he
      exact G.not_isDiag_of_mem_edgeSet (hs e he)
    have hEcard : Nat.card H.edgeSet = #s := by
      rw [hEset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    have hVle : #{v | ∃ u, H.Adj v u} ≤ #({v | ∃ e ∈ s, v ∈ e} : Finset V) := by
      refine Finset.card_le_card fun v hv => ?_
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      obtain ⟨u, hu⟩ := hv
      exact ⟨_, ((SimpleGraph.fromEdgeSet_adj _).1 hu).1, Sym2.mem_mk_left v u⟩
    omega
end AlonTarsi
