-- Prove2me | Definitions.hex_4c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordinatesEqOfEisensteinPowMulInverseMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoordinatesEqOfEisensteinPowMulInverseMatrix
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:27.472823+00:00
-- url     : https://prove2.me/theorems/4cc4119e-e466-567d-8109-ee2143f608a8
-- title:
--   Coordinates Eq Of Eisenstein Pow Mul Inverse Matrix
-- statement:
--   Definitions and structural lemmas for Coordinates Eq Of Eisenstein Pow Mul Inverse Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoordinatesEqOfEisensteinPowMulInverseMatrix.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_47.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEisensteinPowMulPhiMatrixInvAhat
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapMemNonZeroDivisorsAdicCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
namespace GlobalTheory.BK.CoordInv
section Gen
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end Gen
end GlobalTheory.BK.CoordInv


