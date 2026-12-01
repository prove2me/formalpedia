-- Prove2me | Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
-- name    : GreedyUniformity_MixedSpiderBiasFormula
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T19:06:55.604415+00:00
-- url     : https://prove2.me/theorems/ddbc8bbe-b319-55a6-95b0-0671c1b3a7b4
-- title:
--   Mixed Spider Bias Formula
-- statement:
--   Definitions and structural lemmas for Mixed Spider Bias Formula, from jfairfaxball-348 (jfairfaxball-348/Greedy-Uniformity-on-Trees; see pinned Apache-2.0 LICENSE and README.md)'s pinned Greedy uniformity on finite trees: K1/K2 characterization and mixed-spider bias bounds development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jfairfaxball-348/Greedy-Uniformity-on-Trees/blob/1733c29a5165148d71a2f0bd1ed2dcd7c35309ce/GreedyUniformity/MixedSpiderBiasFormula.lean

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
set_option autoImplicit true
@[expose] public section
@[expose] public section
open scoped BigOperators
namespace GreedyUniformity
def mixedSpiderUniformMass (k : ℕ) : ℚ :=
  1 / ((mixedSpiderN k : ℚ) + 1)
noncomputable def mixedSpiderFormulaBias (k l : ℕ) : ℚ :=
  (1 / 2 : ℚ) *
    (|mixedSpiderCenterFormula k l - mixedSpiderUniformMass k| +
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℚ) *
          |mixedSpiderNoncenterFormula k l j -
            mixedSpiderUniformMass k|)
noncomputable def mixedSpiderTunedExpectation (k : ℕ) : ℚ :=
  (1 / 2 : ℚ) *
    (binomialAverageQ k
        (fun j =>
          mixedSpiderW k j ^ 2 /
            (mixedSpiderA k ^ 2 *
              (mixedSpiderA k + mixedSpiderW k j))) +
      binomialAverageQ k
        (fun j =>
          |mixedSpiderW k j| /
            (mixedSpiderA k *
              (mixedSpiderA k + mixedSpiderW k j))))
end GreedyUniformity


