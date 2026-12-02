-- Prove2me | solution 1 for TuranStability.Furedi.exists_partition_symmDiff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:48:45.819924+00:00
-- url     : https://prove2.me/submissions/861f4b7d-9d37-42b7-80b5-7ec10e1b8f27

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi
public import Theorems.hex_c8.hex_0b.Thm_TuranStability_Furedi_card_edgeSet_add_le
public import Theorems.hex_23.hex_bf.Thm_TuranStability_Furedi_ncard_comap_le_turanNumber

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
namespace Furedi
theorem _root_.solution (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ f : V → Fin p, (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ t ∧
      (symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard ≤ 3 * t := by
  obtain ⟨f, hf⟩ := card_edgeSet_add_le G hp hG
  have hK := ncard_comap_le_turanNumber f
  refine ⟨f, ?_⟩
  set K := (⊤ : SimpleGraph (Fin p)).comap f
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard G.edgeSet K.edgeSet
  have hsplit2 := Set.ncard_inter_add_ncard_sdiff_eq_ncard K.edgeSet G.edgeSet
  rw [Set.inter_comm, ← edgeSet_inf, ← edgeSet_sdiff] at hsplit2
  rw [← edgeSet_inf, ← edgeSet_sdiff] at hsplit
  refine ⟨by omega, ?_⟩
  have hu : (symmDiff G K).edgeSet.ncard ≤ (G \ K).edgeSet.ncard + (K \ G).edgeSet.ncard := by
    rw [symmDiff_def, edgeSet_sup]
    exact Set.ncard_union_le _ _
  omega
end Furedi
