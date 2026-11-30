-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx8.xC_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T03:35:59.333329+00:00
-- url     : https://prove2.me/submissions/163fb314-241f-4bf4-a33a-75f584b393f4

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_12.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferRtt
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_e2.hex_b9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ComplexifiedDerivativeCommutator
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_48.hex_26.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GammaFamilyCommuteGenerators
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_67.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulIntegralStatement
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Theorems.hex_f5.hex_ce.Thm_Formalism_FourierDecayAlt_P_Qx8_one_mem_Icc
import Theorems.hex_e9.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx8_first_projection_preserves_ok
import Theorems.hex_58.hex_e0.Thm_Formalism_FourierDecayAlt_P_Qx8_rho_int
import Theorems.hex_46.hex_2f.Thm_Formalism_FourierDecayAlt_P_types_complete
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_types_interlace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx8
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.M
variable {P : M.Par}
namespace Formalism.FourierDecayAlt.P.Qx8
theorem _root_.solution (h : P.OK) (ρ : Ty P) : ∃ σ : Ty (P1 P), ∀ Y, xC (P1 P) σ Y = xC P ρ Y := by
  have hI := types_interlace P h ρ
  obtain ⟨n₁, hn₁⟩ := h.int_u' 1 (one_mem_Icc h)
  obtain ⟨σ, hσ⟩ := (types_complete (P1 P) (first_projection_preserves_ok h)).1 (rho P ρ)
    (fun i hi => ⟨(hI i hi).2.1, (hI i hi).2.1, (hI i hi).2.2.2, (hI i hi).2.2.2⟩)
    (fun i hi => by
      obtain ⟨n, hn⟩ := rho_int h ρ i hi
      refine ⟨n - n₁, ?_⟩
      show rho P ρ i - P.u' 1 - 1 / 2 = _
      push_cast; linarith)
  refine ⟨σ, fun Y => ?_⟩
  unfold xC
  exact Finset.prod_congr rfl fun i hi => by rw [hσ i hi]
end Formalism.FourierDecayAlt.P.Qx8
