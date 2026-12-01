-- Prove2me | Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
-- name    : GreedyUniformity_MixedSpiderExceptional
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:10:36.475576+00:00
-- url     : https://prove2.me/theorems/25387493-88db-59a2-ba20-57ce8e89bf5d
-- title:
--   Mixed Spider Exceptional
-- statement:
--   Definitions and structural lemmas for Mixed Spider Exceptional, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderExceptional.lean

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
open MixedSpiderVertex
section Exceptional
variable {k l : ℕ}
noncomputable def mixedSpiderFirstCenterPatternOrders
    (S T : Finset (Fin k)) :
    Finset (List (MixedSpiderVertex k l)) := by
  classical
  let R := mixedSpiderRelevant (l := l) S
  let hR : R.Nonempty := mixedSpiderRelevant_nonempty S
  exact (firstInFinsetOrders R hR center).filter fun order =>
    mixedSpiderArmPattern order = T
noncomputable def mixedSpiderExceptionalOrders
    (S : Finset (Fin k)) :
    Finset (List (MixedSpiderVertex k l)) :=
  mixedSpiderFirstCenterPatternOrders (l := l) S S
end Exceptional
end GreedyUniformity


