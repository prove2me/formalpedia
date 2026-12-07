-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.gx_swp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:25:01.100509+00:00
-- url     : https://prove2.me/submissions/049bc536-a14a-489a-9087-04b222f7467a

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralUnitPowDecayLeStatement
import Definitions.hex_2f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableWhittakerInnerQuotientInvStatement
import Definitions.hex_c5.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTopStatement
import Definitions.hex_8d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorusStatement
import Definitions.hex_44.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionPeriodUnipotentSecond
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_CompanionTheory_PerUC_rr_swp
import Theorems.hex_c9.hex_1f.Thm_GlobalTheory_CompanionTheory_MajC_col_swp
import Theorems.hex_16.hex_4c.Thm_GlobalTheory_CompanionTheory_MajC_dt_swp
import Theorems.hex_7c.hex_ee.Thm_GlobalTheory_CompanionTheory_MajC_norm_swp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC
namespace GlobalTheory.CompanionTheory.PerUC
theorem _root_.solution (σ : ℝ) (N : ℕ) (h : M22) : gx σ N (GlobalTheory.CompanionTheory.MajC.swp h) = gx σ N h := by
  unfold gx yb
  rw [GlobalTheory.CompanionTheory.MajC.dt_swp, GlobalTheory.CompanionTheory.MajC.col_swp, GlobalTheory.CompanionTheory.MajC.norm_swp, rr_swp]
end GlobalTheory.CompanionTheory.PerUC
