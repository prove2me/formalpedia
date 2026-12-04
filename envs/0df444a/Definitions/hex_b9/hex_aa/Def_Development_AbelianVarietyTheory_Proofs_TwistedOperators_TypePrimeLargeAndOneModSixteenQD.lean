-- Prove2me | Definitions.hex_b9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQD
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePrimeLargeAndOneModSixteenQD
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T12:35:13.624471+00:00
-- url     : https://prove2.me/theorems/b9aa9282-73d6-52c4-800d-9d1700ce54b0
-- title:
--   Type Prime Large And One Mod Sixteen QD
-- statement:
--   Definitions and structural lemmas for Type Prime Large And One Mod Sixteen QD, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypePrimeLargeAndOneModSixteenQD.lean

import Mathlib
import Definitions.hex_99.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Formalism.IndefR.Links
open Formalism.IndefR.Datum (InfFam)
open GlobalTheory.DefFree GlobalTheory.DefLift Polynomial
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.TypePrimeSize
end GlobalTheory.TypePrimeSize


