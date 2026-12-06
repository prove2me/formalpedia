-- Prove2me | Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceHomLatticeIndexEqLocalComponentIndexStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceHomLatticeIndexEqLocalComponentIndexStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:21:55.899687+00:00
-- url     : https://prove2.me/theorems/f3419c10-234e-55fa-8b3e-ddbd57ebfc94
-- title:
--   Inert Place Hom Lattice Index Eq Local Component Index Statement
-- statement:
--   Definitions and structural lemmas for Inert Place Hom Lattice Index Eq Local Component Index Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/InertPlaceHomLatticeIndexEqLocalComponentIndexStatement.lean

import Mathlib
import Definitions.hex_2f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InertPlaceHomLatticeIndexEqLocalComponentIndex
import Definitions.hex_27.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemIntMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar


