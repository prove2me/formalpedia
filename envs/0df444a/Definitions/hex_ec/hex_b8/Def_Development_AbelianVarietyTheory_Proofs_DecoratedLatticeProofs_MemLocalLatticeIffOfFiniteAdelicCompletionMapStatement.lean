-- Prove2me | Definitions.hex_ec.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLocalLatticeIffOfFiniteAdelicCompletionMapStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLocalLatticeIffOfFiniteAdelicCompletionMapStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:31:59.830241+00:00
-- url     : https://prove2.me/theorems/ecb867b4-5ce9-590b-aebf-7aea7364790d
-- title:
--   Mem Local Lattice Iff Of Finite Adelic Completion Map Statement
-- statement:
--   Definitions and structural lemmas for Mem Local Lattice Iff Of Finite Adelic Completion Map Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemLocalLatticeIffOfFiniteAdelicCompletionMapStatement.lean

import Mathlib
import Definitions.hex_a4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLocalLatticeIffOfFiniteAdelicCompletionMap
import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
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


