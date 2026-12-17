-- Prove2me | solution 1 for GlobalTheory.MixDens.NormalCoord.det_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:07:43.010366+00:00
-- url     : https://prove2.me/submissions/89618668-ba36-4b09-82b9-a1a66f4852ae

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernOneEqNegDdcLogDet
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_29.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LminorMapConj
import Definitions.hex_ca.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityUnipotentProductStatement
import Definitions.hex_99.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTriangularConjugateEqDiagonalRatioStatement
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdbarLogDetSubmatrixCurvatureStatement
import Definitions.hex_1c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionTraceSubmatrixConnectionStatement
import Definitions.hex_ff.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagonalEntryConjugateStatement
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_83.hex_bb.Thm_GlobalTheory_T_det_triangular_conjugate_eq_diagonal_ratio
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MixDens GlobalTheory.MixDens.NormalCoord
variable {m : ℕ}
namespace GlobalTheory.MixDens.NormalCoord
theorem _root_.solution {m : ℕ} (n : Low m → ℂ) (T : Matrix (Fin m) (Fin m) ℂ)
    (hT : ∀ a c : Fin m, c < a → T a c = 0) (hTu : IsUnit T.det) :
    (Matrix.of fun s t : Low m => (T⁻¹ * (uni n)⁻¹) s.1.1 t.1.1 * T t.1.2 s.1.2).det =
      ∏ s : Low m, T s.1.2 s.1.2 / T s.1.1 s.1.1 :=
  GlobalTheory.T.det_triangular_conjugate_eq_diagonal_ratio n T hT hTu
end GlobalTheory.MixDens.NormalCoord
