-- Prove2me | Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T05:19:18.318479+00:00
-- url     : https://prove2.me/theorems/9d5cbed2-36a6-4e2e-bc1f-865d157edb2e
-- title:
--   Finite Dimensional Adjoin Range
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Adjoin Range, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteDimensionalAdjoinRange.lean

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
namespace GlobalTheory.PlaceBridge
variable {l : ℕ} [Fact l.Prime]
section Completion
variable {E : Type} [Field E] [NumberField E] (c : E →+* PadicAlgCl l)
end Completion
section Group
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {j : Ω →+* PadicAlgCl l}
end Group
end GlobalTheory.PlaceBridge


