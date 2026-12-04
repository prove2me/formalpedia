-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kunf.incM_map_cA
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:45:08.418985+00:00
-- url     : https://prove2.me/submissions/91cf0200-fa22-49ce-ae53-83e505f03137

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_bb.hex_6f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_ContinuousInFrame
import Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Theorems.hex_51.hex_34.Thm_GlobalTheory_EisBL_DoubledUnipotentRadical_cA_inclR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E}
theorem solution {α β : Type} (A : Matrix α β E) : (incM F A).map (cA σ) = incM F (A.map σ) := by
  ext i j; exact GlobalTheory.EisBL.DoubledUnipotentRadical.cA_inclR σ (A i j)
