-- Prove2me | solution 1 for TuranStability.exists_partition_symmDiff_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:08:33.447974+00:00
-- url     : https://prove2.me/submissions/1cd93e55-7bc6-413f-a8f5-b6709251f890

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_2c.hex_5a.Thm_TuranStability_Furedi_exists_partition_symmDiff_le


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {V : Type*} [Fintype V]
namespace TuranStability
theorem _root_.solution (G : SimpleGraph V) {p t : ℕ} (hp : 0 < p)
    (hG : G.CliqueFree (p + 1)) (ht : (SimpleGraph.turanGraph (card V) p).edgeFinset.card ≤ G.edgeSet.ncard + t) :
    ∃ f : V → Fin p, (G \ (⊤ : SimpleGraph (Fin p)).comap f).edgeSet.ncard ≤ t ∧
      (symmDiff G ((⊤ : SimpleGraph (Fin p)).comap f)).edgeSet.ncard ≤ 3 * t :=
  _root_.Furedi.exists_partition_symmDiff_le G hp hG ht
end TuranStability
