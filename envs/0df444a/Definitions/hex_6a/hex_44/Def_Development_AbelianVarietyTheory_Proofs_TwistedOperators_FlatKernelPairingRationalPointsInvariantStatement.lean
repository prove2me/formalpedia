-- Prove2me | Definitions.hex_6a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatKernelPairingRationalPointsInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatKernelPairingRationalPointsInvariantStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T17:53:27.984436+00:00
-- url     : https://prove2.me/theorems/6a440be3-b5c6-56e0-94cf-c8a1a0ea2d71
-- title:
--   Flat Kernel Pairing Rational Points Invariant Statement
-- statement:
--   Definitions and structural lemmas for Flat Kernel Pairing Rational Points Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FlatKernelPairingRationalPointsInvariantStatement.lean

import Mathlib
import Definitions.hex_30.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlatKernelPairingRationalPointsInvariant
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_fe.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_XLastLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc


