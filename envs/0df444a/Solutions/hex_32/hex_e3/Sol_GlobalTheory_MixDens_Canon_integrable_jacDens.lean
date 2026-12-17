-- Prove2me | solution 1 for GlobalTheory.MixDens.Canon.integrable_jacDens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:49:02.065153+00:00
-- url     : https://prove2.me/submissions/c5099f81-f6fd-44e8-9873-94618426257d

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_6e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralLeadingMinorFlagDensityPosDef
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_StarInvMulVecDotProductMulVecInvMulVec
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_db.hex_e2.Thm_GlobalTheory_FlagFibre_FlagInt_lintegral_dens
import Theorems.hex_a9.hex_9a.Thm_GlobalTheory_FlagFibre_dens_nonneg
import Theorems.hex_28.hex_fb.Thm_GlobalTheory_FlagFibre_measurable_dens
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.MixDens
open GlobalTheory.FlagFibre (Low uni dens)
open scoped ComplexOrder MatrixOrder
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.Canon
variable {m : ℕ}
namespace GlobalTheory.MixDens.Canon
theorem _root_.solution {G : Matrix (Fin m) (Fin m) ℂ} (hG : G.PosDef) : Integrable (jacDens G) := by
  refine Integrable.mul_const ⟨(FlagFibre.measurable_dens _).aestronglyMeasurable, ?_⟩ _
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (FlagFibre.dens_nonneg _)),
    FlagFibre.FlagInt.lintegral_dens m Gᵀ hG.transpose]
  exact ENNReal.ofReal_lt_top
end GlobalTheory.MixDens.Canon
