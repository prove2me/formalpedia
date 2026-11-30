-- Prove2me | solution 1 for GlobalTheory.K5.ReprSpan.mem_adjoin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:15.111994+00:00
-- url     : https://prove2.me/submissions/17782fba-58c8-48e1-b51e-563d8dc34d40

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_4f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulMemSpanAlgebraicOverPadicIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.ReprSpan
open Polynomial
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.ReprSpan
theorem _root_.solution (z : Ω) :
    z ∈ Algebra.adjoin (O0 p) {x : Ω | IsAlgZp p x} ↔
      z ∈ Submodule.span (O0 p) {x : Ω | IsAlgZp p x} := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span]
  have hcl : (Submonoid.closure {x : Ω | IsAlgZp p x} : Set Ω) = {x | IsAlgZp p x} := by
    rw [show {x : Ω | IsAlgZp p x} = (algZpMonoid p Ω : Set Ω) from rfl, Submonoid.closure_eq]
  rw [hcl]
end GlobalTheory.K5.ReprSpan
