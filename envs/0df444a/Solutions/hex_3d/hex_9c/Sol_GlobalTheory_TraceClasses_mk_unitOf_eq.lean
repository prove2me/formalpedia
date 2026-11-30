-- Prove2me | solution 1 for GlobalTheory.TraceClasses.mk_unitOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:04.572446+00:00
-- url     : https://prove2.me/submissions/c8290df3-587b-4d1c-97d3-aaa6bd1d7e18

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
theorem _root_.solution (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] {t : (plus P)ˣ} {s : (k ⊗[(maximalRealSubfield E)] plus P)ˣ}
    (h : IsValue (1 ⊗ₜ d) ((s : k ⊗[(maximalRealSubfield E)] plus P) * 1 ⊗ₜ ((t : plus P)⁻¹))) :
    (unitOf P k t : NormClass P k) = s := by
  rw [QuotientGroup.eq, mem_norms_iff P h0 hθ k hd, mul_comm, ← map_inv]
  rwa [← Units.val_inv_eq_inv_val] at h
end GlobalTheory.TraceClasses
