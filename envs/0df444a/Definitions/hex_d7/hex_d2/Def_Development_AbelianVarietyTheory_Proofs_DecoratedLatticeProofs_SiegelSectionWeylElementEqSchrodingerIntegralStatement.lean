-- Prove2me | Definitions.hex_d7.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelSectionWeylElementEqSchrodingerIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelSectionWeylElementEqSchrodingerIntegralStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-08T17:23:39.755436+00:00
-- url     : https://prove2.me/theorems/d7d26ac1-c5ef-5a35-9abb-d072728bad89
-- title:
--   Siegel Section Weyl Element Eq Schrodinger Integral Statement
-- statement:
--   Definitions and structural lemmas for Siegel Section Weyl Element Eq Schrodinger Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SiegelSectionWeylElementEqSchrodingerIntegralStatement.lean

import Mathlib
import Definitions.hex_17.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelSectionWeylElementEqSchrodingerIntegral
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


