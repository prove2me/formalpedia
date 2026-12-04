-- Prove2me | Definitions.hex_6b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalIsometryNormalisesIsotropicUnipotentRadiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalIsometryNormalisesIsotropicUnipotentRadiStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:37:20.044729+00:00
-- url     : https://prove2.me/theorems/6be41252-6a3c-55fa-8dd0-50b719b00647
-- title:
--   Rational Isometry Normalises Isotropic Unipotent Radi Statement
-- statement:
--   Definitions and structural lemmas for Rational Isometry Normalises Isotropic Unipotent Radi Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RationalIsometryNormalisesIsotropicUnipotentRadiStatement.lean

import Mathlib
import Definitions.hex_69.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalIsometryNormalisesIsotropicUnipotentRadi
import Definitions.hex_c5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MulVecPairVecDiag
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
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.Dich
open Matrix


