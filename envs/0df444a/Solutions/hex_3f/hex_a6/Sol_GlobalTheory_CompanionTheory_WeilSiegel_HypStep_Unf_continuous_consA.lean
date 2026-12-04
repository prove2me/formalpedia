-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.continuous_consA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:53.974038+00:00
-- url     : https://prove2.me/submissions/2d7836cd-50c0-43e3-8443-a603af388ef7

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_51.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitExtensionFundamentalDomainStatement
import Definitions.hex_f3.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainFibrationVolumeStatement
import Definitions.hex_b2.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelicStatement
import Definitions.hex_53.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalUnitaryMovesIsotropicFrameStatement
import Definitions.hex_c2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumByFirstVectorStatement
import Definitions.hex_15.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicFramesSumByOrbitStatement
import Definitions.hex_9b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FramesSumInvariantUnderStabiliserStatement
import Definitions.hex_c3.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicFramesUnitaryStableStatement
import Definitions.hex_ec.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicPlaneUnfoldingIntegral
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
theorem _root_.solution {K : Type} [Zero K] [One K] [TopologicalSpace K] {M n : ℕ} :
    Continuous (fun p : (Fin 1 → Fin n → K) × (Fin n → Fin M → K) => consA p.1 p.2) := by
  refine continuous_pi fun j => continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) j
  · exact continuous_const
  · refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
    · exact (continuous_apply j).comp ((continuous_apply (0 : Fin 1)).comp continuous_fst)
    · exact continuous_const
    · exact (continuous_apply i).comp ((continuous_apply j).comp continuous_snd)
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
