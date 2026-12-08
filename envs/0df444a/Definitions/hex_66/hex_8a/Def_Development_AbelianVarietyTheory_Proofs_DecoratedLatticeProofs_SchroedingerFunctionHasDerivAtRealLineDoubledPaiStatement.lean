-- Prove2me | Definitions.hex_66.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchroedingerFunctionHasDerivAtRealLineDoubledPaiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchroedingerFunctionHasDerivAtRealLineDoubledPaiStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T03:23:54.262397+00:00
-- url     : https://prove2.me/theorems/668a9597-6e54-5486-8d79-a44f7f3f0f38
-- title:
--   Schroedinger Function Has Deriv At Real Line Doubled Pai Statement
-- statement:
--   Definitions and structural lemmas for Schroedinger Function Has Deriv At Real Line Doubled Pai Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SchroedingerFunctionHasDerivAtRealLineDoubledPaiStatement.lean

import Mathlib
import Definitions.hex_a8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchroedingerFunctionHasDerivAtRealLineDoubledPai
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


