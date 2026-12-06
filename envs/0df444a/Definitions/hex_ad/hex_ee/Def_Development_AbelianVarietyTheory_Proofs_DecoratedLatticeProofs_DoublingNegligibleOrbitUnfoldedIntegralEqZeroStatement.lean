-- Prove2me | Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingNegligibleOrbitUnfoldedIntegralEqZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingNegligibleOrbitUnfoldedIntegralEqZeroStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:53:18.362013+00:00
-- url     : https://prove2.me/theorems/adee8c03-4e3d-5dad-ae69-6be239819338
-- title:
--   Doubling Negligible Orbit Unfolded Integral Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Doubling Negligible Orbit Unfolded Integral Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingNegligibleOrbitUnfoldedIntegralEqZeroStatement.lean

import Mathlib
import Definitions.hex_01.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingNegligibleOrbitUnfoldedIntegralEqZero
import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingClassOffOpenOrbitFixedByUnipotentRadicalStatement
import Definitions.hex_9c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldingZeroMeanNormalizedSubgroup
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP


