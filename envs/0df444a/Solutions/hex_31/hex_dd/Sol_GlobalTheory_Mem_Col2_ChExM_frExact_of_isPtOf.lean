-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.ChExM.frExact_of_isPtOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:57:38.12154+00:00
-- url     : https://prove2.me/submissions/5a768a73-80a7-425f-b67b-d04400373898

import Mathlib
import Definitions.hex_34.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCutQGrp
import Definitions.hex_90.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepLevelConjBaseLatticeUnitaryStatement
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitLocalLevelFirstFactorReadsComponentStatement
import Definitions.hex_08.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBasePointUnitaryNormalisesLevelStatement
import Definitions.hex_93.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalLevelCharacterFiniteOrderStatement
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OpenLevelCutByCosetStabiliserStatement
import Definitions.hex_ea.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugatedChartDataLocalLevelAtQStatement
import Definitions.hex_ef.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExactOfIsAdelicPointOfFramedLatticeStatement
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevelIffFramesOnPointsStatement
import Definitions.hex_71.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartCharacterFramesOnPointsStatement
import Definitions.hex_77.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartClassesBijectiveOrbitsFramedLatticesStatement
import Definitions.hex_6a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartClassStabiliserRationalPartsStatement
import Definitions.hex_33.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetMovesWithFrameChangeStatement
import Definitions.hex_ad.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepPointDeterminedByLatticeInvariantsStatement
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetsInFramesEqIffReductionsStatement
import Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStepPointGivenReductionsCosetsStatement
import Definitions.hex_f3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetTwistPrimeEmptyOrCosetStatement
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelAtTwistPrimesIsOpenStatement
import Definitions.hex_81.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemberLevelPrimeNotUnderTwistPrimeStatement
import Definitions.hex_d5.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteOrderChartsMiddleSteps
import Theorems.hex_45.hex_5a.Thm_GlobalTheory_T_framesExact_of_isAdelicPointOfFramedLattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.MemChart Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.ChExM
open GlobalTheory.Mem.Col2.ChEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] {ST SG Q : Finset (Pl E)}
namespace GlobalTheory.Mem.Col2.ChExM
theorem _root_.solution {K : Type} [Field K] {Θ : LevQFam E K n Q} (q : QLoc hc n Q Θ) (hQ : ∀ P : Q, conjPrime₂ P.1 ≠ P.1)
    {g : GL (Fin n) (AfE F E)} {p : DecoF E n ST SG Q} (h : IsPtOf hc g p) : g ∈ UAd hc n ∧ FrExact q g p :=
  GlobalTheory.T.framesExact_of_isAdelicPointOfFramedLattice hc n q hQ h
end GlobalTheory.Mem.Col2.ChExM
