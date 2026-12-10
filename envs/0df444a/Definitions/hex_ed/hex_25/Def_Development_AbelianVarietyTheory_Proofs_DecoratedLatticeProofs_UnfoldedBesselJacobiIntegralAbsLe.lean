-- Prove2me | Definitions.hex_ed.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiIntegralAbsLe
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiIntegralAbsLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:17:01.485486+00:00
-- url     : https://prove2.me/theorems/ed252126-e710-5d3d-ab17-9186f83fd3bc
-- title:
--   Unfolded Bessel Jacobi Integral Abs Le
-- statement:
--   Definitions and structural lemmas for Unfolded Bessel Jacobi Integral Abs Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnfoldedBesselJacobiIntegralAbsLe.lean

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_5f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingLevelsAndStepsHaarMeasuresExist
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagUnipotentFundamentalDomainLayersIntegralStatement
import Definitions.hex_1e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldNormBaseTermTranslate
import Definitions.hex_15.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrbitSumModerateGrowth
import Definitions.hex_ff.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BaseTermNormCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
namespace GlobalTheory.Unf.UnfoldBound
end GlobalTheory.Unf.UnfoldBound
end


