-- Prove2me | Definitions.hex_7b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSummableBoundSchwartzMajorantRationalTransStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSummableBoundSchwartzMajorantRationalTransStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T01:37:15.396439+00:00
-- url     : https://prove2.me/theorems/7b88d406-eb79-538f-846b-04886be765de
-- title:
--   Exists Summable Bound Schwartz Majorant Rational Trans Statement
-- statement:
--   Definitions and structural lemmas for Exists Summable Bound Schwartz Majorant Rational Trans Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsSummableBoundSchwartzMajorantRationalTransStatement.lean

import Mathlib
import Definitions.hex_e9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSummableBoundSchwartzMajorantRationalTrans
import Definitions.hex_5c.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SchwartzBruhatMixedFamilies
import Definitions.hex_fc.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealSizeNonneg
import Definitions.hex_24.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HeckeFormNSOfHeckeForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.SWLaw
open GlobalTheory.Core.Rk.SW
open scoped ContDiff


