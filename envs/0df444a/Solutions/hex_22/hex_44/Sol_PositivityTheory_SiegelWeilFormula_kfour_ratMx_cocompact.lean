-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kfour.ratMx_cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:13:32.191239+00:00
-- url     : https://prove2.me/submissions/5ab86698-3f1b-449c-9bf3-591625f3ab62

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_e1.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_UnitsBorelSpace_BorelSpaceDoubledGroup
import Definitions.hex_52.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Theorems.hex_88.hex_b2.Thm_PositivityTheory_SiegelWeilFormula_kfour_exists_compact_AE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.kfour
theorem _root_.solution (p q : ℕ) : ∃ K : Set (Mx F E p q), IsCompact K ∧ ∀ x, ∃ γ ∈ ratMx F E p q, γ + x ∈ K := by
  obtain ⟨C, hC, hCx⟩ := exists_compact_AE (F := F) (E := E)
  refine ⟨Set.univ.pi fun _ => Set.univ.pi fun _ => C,
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hC, fun x => ?_⟩
  choose X hX using fun i j => hCx (x i j)
  exact ⟨incM F (Matrix.of X), mem_ratMx.2 ⟨_, rfl⟩, fun i _ j _ => hX i j⟩
end PositivityTheory.SiegelWeilFormula.kfour
