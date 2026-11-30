-- Prove2me | solution 1 for GlobalTheory.TraceClasses.isValue_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:33:57.459581+00:00
-- url     : https://prove2.me/submissions/e69a9a0f-96a7-4f67-bcdb-6225145edd76

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_14.hex_21.Thm_GlobalTheory_TraceClasses_mem_norms_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.QuadSymbol GlobalTheory.IndefiniteRowSideFullHecke.SelfReciprocalLocalField GlobalTheory.HermLocal
open scoped TensorProduct Matrix ComplexConjugate
open GlobalTheory GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ) {d : plus P}
  (hd : (d : Fld P) = algebraMap E _ θ * algebraMap E _ θ)
include h0 hθ
include hd
namespace GlobalTheory.TraceClasses
theorem _root_.solution (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] {u x : (k ⊗[(maximalRealSubfield E)] plus P)ˣ}
    (h : (u : NormClass P k) = x) (hu : IsValue (1 ⊗ₜ d) u.1) : IsValue (1 ⊗ₜ d) x.1 := by
  have h3 := mul_mem ((mem_norms_iff P h0 hθ k hd u).2 hu) (QuotientGroup.eq.1 h)
  rw [mul_inv_cancel_left] at h3
  exact (mem_norms_iff P h0 hθ k hd x).1 h3
end GlobalTheory.TraceClasses
