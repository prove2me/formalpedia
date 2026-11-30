-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm.isUnit_det_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:46:25.091759+00:00
-- url     : https://prove2.me/submissions/e58e6cb4-03e9-4029-b760-02f7bd1bbd1d

import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_19.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsLocalTwistTrivializationStatement
import Definitions.hex_44.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsReversedTriangularFrameChangeStatement
import Definitions.hex_42.hex_02.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsTriangularRegularFrameChangeStatement
import Definitions.hex_25.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetFacGMatEqOne
import Definitions.hex_ec.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptBasesLinearIndependentSpan
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle
import Definitions.hex_c5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HodgeCptFrameTwistDegree
import Theorems.hex_e8.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_isUnit
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun
set_option maxHeartbeats 4000000
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
theorem _root_.solution {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin r) (Fin r) R) (hM : IsUnit M.det) :
    IsUnit (Matrix.of fun a b => M a (Fin.rev b)).det := by
  have e : (Matrix.of fun a b => M a (Fin.rev b)) = M.submatrix id (Fin.revPerm : Equiv.Perm (Fin r)) := by
    ext a b; rfl
  rw [e, Matrix.det_permute']
  exact IsUnit.mul ((Units.isUnit _).map (Int.castRingHom R)) hM
end GlobalTheory.CompanionTheory.Ar.PB.FMX.RootsOm
