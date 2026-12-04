-- Prove2me | Definitions.hex_8a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLagrangianTransverseInOpenOrbitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLagrangianTransverseInOpenOrbitStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:57:24.34564+00:00
-- url     : https://prove2.me/theorems/8a2aca08-dad0-5ade-9246-72fe354d51e6
-- title:
--   Doubled Lagrangian Transverse In Open Orbit Statement
-- statement:
--   Definitions and structural lemmas for Doubled Lagrangian Transverse In Open Orbit Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/DoubledLagrangianTransverseInOpenOrbitStatement.lean

import Mathlib
import Definitions.hex_5e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubledLagrangianTransverseInOpenOrbit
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


