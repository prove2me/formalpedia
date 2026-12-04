-- Prove2me | Definitions.hex_12.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCardCosetsDiagonalDoubleCosetGLStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCardCosetsDiagonalDoubleCosetGLStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:28:04.578008+00:00
-- url     : https://prove2.me/theorems/12bad17d-d65d-52b5-a9c1-14380687c9aa
-- title:
--   Has Sum Card Cosets Diagonal Double Coset GLStatement
-- statement:
--   Definitions and structural lemmas for Has Sum Card Cosets Diagonal Double Coset GLStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumCardCosetsDiagonalDoubleCosetGLStatement.lean

import Mathlib
import Definitions.hex_37.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCardCosetsDiagonalDoubleCosetGL
import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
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


