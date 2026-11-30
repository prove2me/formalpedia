-- Prove2me | solution 1 for GlobalTheory.TraceClasses.congrOver_of_mk_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:36:27.517912+00:00
-- url     : https://prove2.me/submissions/3e9a0c2d-f30a-4e87-bb45-626ed5e21c05

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
import Theorems.hex_95.hex_ea.Thm_GlobalTheory_TraceClasses_isometric_tmul_iff
import Theorems.hex_93.hex_c2.Thm_GlobalTheory_TraceClasses_mem_classes_iff
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm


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
namespace GlobalTheory.TraceClasses
theorem _root_.solution (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
    {G : Matrix (Fin r) (Fin r) E} {t : (plus P)ˣ} {s : (k ⊗[(maximalRealSubfield E)] plus P)ˣ}
    (h : (unitOf P k t : NormClass P k) = s) (hs : Isometric P k G s) : CongrOver k G (gramRat P B t) :=
  (isometric_tmul_iff P B k G t).1 ((mem_classes_iff P k G (unitOf P k t)).1 ⟨s, h.symm, hs⟩)
end GlobalTheory.TraceClasses
