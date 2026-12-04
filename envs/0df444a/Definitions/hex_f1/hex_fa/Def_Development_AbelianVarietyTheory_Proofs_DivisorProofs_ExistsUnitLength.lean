-- Prove2me | Definitions.hex_f1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitLength
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:13:55.31203+00:00
-- url     : https://prove2.me/theorems/f1fa6739-f527-5b8b-84e6-dab75685623d
-- title:
--   Exists Unit Length
-- statement:
--   Definitions and structural lemmas for Exists Unit Length, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnitLength.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.InvolutionTraceUnit
open Polynomial IsLocalRing
section Local
variable {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O]
end Local
section Lattice
variable {O E V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field E] [Algebra O E]
  [IsFractionRing O E] [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
end Lattice
end GlobalTheory.InvolutionTraceUnit


