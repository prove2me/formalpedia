-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.topRow_ker_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:05:02.413986+00:00
-- url     : https://prove2.me/submissions/9e0bd4ad-e997-416f-9f86-79cc58992c13

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_94.hex_b0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasure
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Theorems.hex_ae.hex_73.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_topRow_mul
import Theorems.hex_3b.hex_9d.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_col
import Theorems.hex_04.hex_66.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_toMatrix_row
import Theorems.hex_1f.hex_91.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_ker_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
variable (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
theorem _root_.solution (x y : (piR R σ J).ker) (v : Fin M → R ⊗[F] E) :
    topRow (matP R σ J ((x * y : (piR R σ J).ker) : stabilizer₂ R σ J)) v =
      topRow (matP R σ J x.1) v + topRow (matP R σ J y.1) v :=
  topRow_mul (toMatrix_col R σ J x.1 0) (toMatrix_row R σ J y.1) (ker_blk R σ J y.2) v
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
