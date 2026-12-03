-- Prove2me | Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T05:36:37.363885+00:00
-- url     : https://prove2.me/theorems/c11d3c85-6958-5020-9081-a6f2e793a125
-- title:
--   Exists Frames Of Hol Periods
-- statement:
--   Definitions and structural lemmas for Exists Frames Of Hol Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFramesOfHolPeriods.lean

import Mathlib
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_00.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_IsStrictDom
import Definitions.hex_7b.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPfC
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HolChartLift
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up
open GlobalTheory.TorsionHolomorphic
open scoped Matrix
section Matrices
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
def mixRows {r : ℕ} (q : ℕ) (Y Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun i a => if (i : ℕ) < q then Y i a else Z i a
def mixCols {r : ℕ} (q : ℕ) (Y Z : Matrix (Fin r) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a j => if (j : ℕ) < q then Y a j else Z a j
end Matrices
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {W : Type} [NormedAddCommGroup W]
  [NormedSpace ℂ W]
section Periods
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.Frames GlobalTheory.FrameUnif
end Periods
end GlobalTheory.HolChartLift


