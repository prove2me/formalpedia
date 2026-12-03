-- Prove2me | Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:45:44.302727+00:00
-- url     : https://prove2.me/theorems/08a88765-1dd9-59cc-ad13-fbdcd624826e
-- title:
--   Adelic Unitary Supported At Finite Place Eq Local Unitar
-- statement:
--   Definitions and structural lemmas for Adelic Unitary Supported At Finite Place Eq Local Unitar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar.lean

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
namespace GlobalTheory.SuppLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
variable [NumberField E] [StarRing E] (hc : CMData F E) (V : HSpace E)
end GlobalTheory.SuppLocal


