-- Prove2me | Definitions.hex_0a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLevelOfTypePlaceReductionsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLevelOfTypePlaceReductionsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T03:12:52.952499+00:00
-- url     : https://prove2.me/theorems/0ae7c378-e9d4-5344-822e-5871a53fb060
-- title:
--   Mem Level Of Type Place Reductions Statement
-- statement:
--   Definitions and structural lemmas for Mem Level Of Type Place Reductions Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemLevelOfTypePlaceReductionsStatement.lean

import Mathlib
import Definitions.hex_73.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemLevelOfTypePlaceReductions
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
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


