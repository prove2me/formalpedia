-- Prove2me | Definitions.hex_8c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialLTrivialRepTwistEqProdHeckeLStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialLTrivialRepTwistEqProdHeckeLStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:01:54.974749+00:00
-- url     : https://prove2.me/theorems/8cc6f3fd-d233-5b18-ac12-6e65c971c8f3
-- title:
--   Partial LTrivial Rep Twist Eq Prod Hecke LStatement
-- statement:
--   Definitions and structural lemmas for Partial LTrivial Rep Twist Eq Prod Hecke LStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialLTrivialRepTwistEqProdHeckeLStatement.lean

import Mathlib
import Definitions.hex_b9.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialLTrivialRepTwistEqProdHeckeL
import Definitions.hex_1d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalFormAniso
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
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


