-- Prove2me | Definitions.hex_65.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OfMulTrivialAtPlacesSubsetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_OfMulTrivialAtPlacesSubsetStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:58:56.178203+00:00
-- url     : https://prove2.me/theorems/65f808fa-05b3-5c09-9526-2d2b401e2fc2
-- title:
--   Of Mul Trivial At Places Subset Statement
-- statement:
--   Definitions and structural lemmas for Of Mul Trivial At Places Subset Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OfMulTrivialAtPlacesSubsetStatement.lean

import Mathlib
import Definitions.hex_db.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OfMulTrivialAtPlacesSubset
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin


