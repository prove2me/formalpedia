-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Act.C4.lower_block_embedded_parabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:02:26.983316+00:00
-- url     : https://prove2.me/submissions/2c288bad-558e-465b-970e-b07611bcb90f

import Definitions.hex_8c.hex_aa.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_CtSplitOfParts
import Definitions.hex_72.hex_6d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MatrixOfUnipotentFrame
import Definitions.hex_59.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ExistsGlCol
import Definitions.hex_cc.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_SplitPrimeIdeals
import Theorems.hex_c8.hex_91.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_inFrame_j
import Theorems.hex_1e.hex_1a.Thm_PositivityTheory_SiegelWeilFormula_Act_C4_pad_matrix_lower_block
import Theorems.hex_e3.hex_48.Thm_PositivityTheory_SiegelWeilFormula_kunf_isPar_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical ComplexOrder
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C4
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)
namespace PositivityTheory.SiegelWeilFormula.Act.C4
theorem _root_.solution {x : G2 σ L.Y} (hx : ∃ t, IsPar x t) : (inFrame d.b (L.j x)).toBlocks₂₁ = 0 := by
  obtain ⟨t, ht⟩ := hx
  obtain ⟨-, t₀, ht₀⟩ := L.ok.frame
  rw [inFrame_j]
  exact pad_matrix_lower_block L _ ((kunf.isPar_frame ht₀ x t).1 ht).1
end PositivityTheory.SiegelWeilFormula.Act.C4
