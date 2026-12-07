-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KC.e_mul_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:22:08.12321+00:00
-- url     : https://prove2.me/submissions/5de0e0ad-374c-44b5-bab6-ebd11da7e6e5

import Definitions.hex_f9.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_Imports
import Definitions.hex_33.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIntertwine
import Definitions.hex_b8.hex_7f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_ChiWPf
import Theorems.hex_f9.hex_dd.Thm_PositivityTheory_SiegelWeilFormula_KC_sec_spec
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.KC
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.KC
theorem _root_.solution (x : InfinitePlace F → ℂ) : (finOne F • (1 : AE F E)) * sec d x = 0 := by
  rw [smul_mul_assoc, one_mul, (sec_spec d).2.2.1]
end PositivityTheory.SiegelWeilFormula.KC
