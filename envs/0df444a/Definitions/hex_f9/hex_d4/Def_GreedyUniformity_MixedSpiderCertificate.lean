-- Prove2me | Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
-- name    : GreedyUniformity_MixedSpiderCertificate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:06:28.899562+00:00
-- url     : https://prove2.me/theorems/f9d468d3-c704-5fd4-81bc-2d18b6f9389c
-- title:
--   Mixed Spider Certificate
-- statement:
--   Definitions and structural lemmas for Mixed Spider Certificate, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderCertificate.lean

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace GreedyUniformity
open MixedSpiderVertex
section MixedSpiderCertificates
variable {k l : ℕ}
def MixedSpiderNoncenterOrderCertificate
    (S : Finset (Fin k)) (order : List (MixedSpiderVertex k l)) : Prop :=
  IsVertexOrder order ∧
    (∀ i ∈ S, Precedes order (inner i) (outer i)) ∧
    (∀ i ∉ S, Precedes order (outer i) (inner i)) ∧
    ((∃ r : Fin l, Precedes order (leaf r) center) ∨
      ∃ i ∈ S, Precedes order (inner i) center)
def MixedSpiderCenterOrderCertificate
    (order : List (MixedSpiderVertex k l)) : Prop :=
  IsVertexOrder order ∧
    (∀ r : Fin l, Precedes order center (leaf r)) ∧
    (∀ i : Fin k,
      Precedes order center (inner i) ∨
        Precedes order (outer i) (inner i))
end MixedSpiderCertificates
end GreedyUniformity


