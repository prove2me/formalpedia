-- Prove2me | solution 1 for GlobalTheory.MeanTop.DividedSlope.regular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:17:24.563833+00:00
-- url     : https://prove2.me/submissions/3671379b-cac0-44bd-8096-df663e544401

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_b2.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizes
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBarStatement
import Definitions.hex_86.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1BoundStatement
import Definitions.hex_1d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosDividedSlopeWeightsBaseHeight
import Theorems.hex_4b.hex_66.Thm_GlobalTheory_MeanTop_DividedSlope_strictAnti_of_adj
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_MeanTop_DividedSlope_adj_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.DividedSlope
variable {ι : Type} [Fintype ι] {N : ℕ} (W : Wts ι N)
namespace GlobalTheory.MeanTop.DividedSlope
theorem _root_.solution (hW : W.Hyp) (hD : W.IsDiv) (τ : ι) (a b : Fin N) (hab : a < b) :
    reWt W.u' τ b < reWt W.u' τ a :=
  strictAnti_of_adj _ (adj_lt W hW hD τ) a b hab
end GlobalTheory.MeanTop.DividedSlope
