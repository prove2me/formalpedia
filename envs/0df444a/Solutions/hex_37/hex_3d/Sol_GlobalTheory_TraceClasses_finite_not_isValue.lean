-- Prove2me | solution 1 for GlobalTheory.TraceClasses.finite_not_isValue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:39:23.890961+00:00
-- url     : https://prove2.me/submissions/96789aa4-8e3f-423e-bc75-69338e6c7d9a

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_00.hex_15.Thm_GlobalTheory_TraceClasses_isValue_of_mk_eq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_5b.hex_44.Thm_GlobalTheory_TraceClasses_finite_not_form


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
theorem _root_.solution
    (x : ∀ v : HeightOneSpectrum (𝓞 (maximalRealSubfield E)), (v.adicCompletion (maximalRealSubfield E) ⊗[(maximalRealSubfield E)] plus P)ˣ)
    (hu : {v | ¬ IsUnitClass P v (x v)}.Finite) : {v | ¬ IsValue (1 ⊗ₜ d) (x v).1}.Finite := by
  have hd0 : d ≠ 0 := fun h =>
    mul_self_ne_zero.2 ((map_ne_zero (algebraMap E (Fld P))).2 h0) (hd.symm.trans (congrArg Subtype.val h))
  refine (hu.union (finite_not_form (F := (maximalRealSubfield E)) hd0)).subset fun v hv => ?_
  by_cases h : IsUnitClass P v (x v)
  · obtain ⟨u, u1, u2, u3⟩ := h
    exact Or.inr ⟨u, u1, u2, fun h => hv (isValue_of_mk_eq P h0 hθ hd _ u3 h)⟩
  · exact Or.inl h
end GlobalTheory.TraceClasses
