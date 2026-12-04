-- Prove2me | Definitions.hex_fc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralUnramifiedPlacesUnionEqLocalFactorsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralUnramifiedPlacesUnionEqLocalFactorsStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T17:39:43.145139+00:00
-- url     : https://prove2.me/theorems/fc6ceca4-3990-5b73-b6e0-1b123d401361
-- title:
--   Set Integral Unramified Places Union Eq Local Factors Statement
-- statement:
--   Definitions and structural lemmas for Set Integral Unramified Places Union Eq Local Factors Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SetIntegralUnramifiedPlacesUnionEqLocalFactorsStatement.lean

import Mathlib
import Definitions.hex_5c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SetIntegralUnramifiedPlacesUnionEqLocalFactors
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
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


