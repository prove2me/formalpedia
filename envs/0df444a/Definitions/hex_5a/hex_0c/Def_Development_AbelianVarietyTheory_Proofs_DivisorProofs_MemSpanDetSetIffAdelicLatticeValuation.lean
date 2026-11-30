-- Prove2me | Definitions.hex_5a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanDetSetIffAdelicLatticeValuation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:05:59.344067+00:00
-- url     : https://prove2.me/theorems/5a0c2d57-c461-5efc-92d0-0c7c5093ea77
-- title:
--   Mem Span Det Set Iff Adelic Lattice Valuation
-- statement:
--   Definitions and structural lemmas for Mem Span Det Set Iff Adelic Lattice Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSpanDetSetIffAdelicLatticeValuation.lean

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj
open scoped nonZeroDivisors
namespace GlobalTheory.AdelicDetSpan
variable {E : Type} [Field E] [NumberField E]
noncomputable def comp (P : HeightOneSpectrum (𝓞 E)) :
    FiniteAdeleRing (𝓞 E) E →+* P.adicCompletion E where
  toFun x := x P
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
end GlobalTheory.AdelicDetSpan


