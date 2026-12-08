-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij.incM_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:58:31.218653+00:00
-- url     : https://prove2.me/submissions/e24e4801-5b38-4492-84ab-c615fc983237

import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
import Definitions.hex_89.hex_3b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_AlgInjective
import Theorems.hex_cc.hex_c3.Thm_PositivityTheory_SiegelWeilFormula_TBij_alg_injective
import Theorems.hex_e0.hex_ce.Thm_GlobalTheory_BadShare_Basic_alg_injective
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
open scoped Matrix TensorProduct
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.TBij
theorem _root_.solution {α β : Type} : Function.Injective (incM F : Matrix α β E → _) := by
  intro x x' h
  ext i j
  have h1 := congrFun (congrFun h i) j
  exact Algebra.TensorProduct.includeRight_injective (A := AF F) (R := F) (B := E) alg_injective h1
end PositivityTheory.SiegelWeilFormula.TBij
