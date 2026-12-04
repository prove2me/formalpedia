-- Prove2me | Definitions.hex_38.hex_d1.Def_NodeStableProj_Main_SVTWitness
-- name    : NodeStableProj_Main_SVTWitness
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T11:51:33.271728+00:00
-- url     : https://prove2.me/theorems/38d1176a-fd71-53d3-bfa8-7bf59977595d
-- title:
--   A constant c1 for the SVT counter accuracy lemma (witness of NodeStableProj.Main.lemma_3_6)
-- statement:
--   A name for the constant whose existence the proved statement `NodeStableProj.Main.lemma_3_6` asserts: a real number $c_1 > 0$ for which the accuracy property `SVTAccuracy` of the noisy threshold counter holds.
--
--   `NodeStableProj.Witness.c1` is chosen with `Classical.choose` from that statement, so the bundle imports it, and positivity and the accuracy property hold for it by `Classical.choose_spec`. The value of the constant is not specified. It is used to instantiate the hypothesis "let $c_1 > 0$ be a constant for which Lemma 3.6 holds" in a disproof, which may import definitions but not theorems.
-- source:
--   Witness of the prove2.me statement NodeStableProj.Main.lemma_3_6 (Lemma 3.6 of "Node Differential Privacy via Node-Stable Graph Projections", STOC 2027 submission 1257)

import Theorems.hex_78.hex_49.Thm_NodeStableProj_Main_lemma_3_6

/-! The constant `c1` of the accuracy lemma for the SVT counter (Lemma 3.6), chosen by
`Classical.choose` from the proved statement `NodeStableProj.Main.lemma_3_6`. -/

namespace NodeStableProj.Witness

/-- A positive constant for which `SVTAccuracy` holds. -/
noncomputable def c1 : ℝ := Classical.choose NodeStableProj.Main.lemma_3_6

end NodeStableProj.Witness


