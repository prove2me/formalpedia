-- Prove2me | Definitions.hex_d6.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingOpenOrbitUnfoldsToAdelicIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingOpenOrbitUnfoldsToAdelicIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:59.129155+00:00
-- url     : https://prove2.me/theorems/d68606c3-747c-5309-9a6c-4dd66e5c20c0
-- title:
--   Doubling Open Orbit Unfolds To Adelic Integral Statement
-- statement:
--   Definitions and structural lemmas for Doubling Open Orbit Unfolds To Adelic Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoublingOpenOrbitUnfoldsToAdelicIntegralStatement.lean

import Mathlib
import Definitions.hex_7b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingOpenOrbitUnfoldsToAdelicIntegral
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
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


