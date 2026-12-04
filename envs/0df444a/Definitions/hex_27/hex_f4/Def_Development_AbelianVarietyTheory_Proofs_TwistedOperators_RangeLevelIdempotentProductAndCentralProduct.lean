-- Prove2me | Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProduct
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeLevelIdempotentProductAndCentralProduct
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:35:08.998052+00:00
-- url     : https://prove2.me/theorems/27f4704d-3baa-5da5-991e-0122ba4dd306
-- title:
--   Range Level Idempotent Product And Central Product
-- statement:
--   Definitions and structural lemmas for Range Level Idempotent Product And Central Product, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RangeLevelIdempotentProductAndCentralProduct.lean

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
namespace GlobalTheory.LevRange
end GlobalTheory.LevRange


