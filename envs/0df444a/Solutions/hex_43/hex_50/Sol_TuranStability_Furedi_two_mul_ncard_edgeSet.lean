-- Prove2me | solution 1 for TuranStability.Furedi.two_mul_ncard_edgeSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T10:46:51.496543+00:00
-- url     : https://prove2.me/submissions/8272a012-8437-4e72-9129-55d7cc71f4ad

module
public import Mathlib
public import Definitions.hex_3e.hex_64.Def_TuranStability_Furedi

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]
namespace Furedi
theorem _root_.solution {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * H.edgeSet.ncard = ∑ u, ∑ v, if H.Adj u v then 1 else 0 := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun u _ => ?_
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
end Furedi
