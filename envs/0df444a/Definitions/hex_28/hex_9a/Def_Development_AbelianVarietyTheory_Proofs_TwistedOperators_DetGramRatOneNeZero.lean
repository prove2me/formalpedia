-- Prove2me | Definitions.hex_28.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetGramRatOneNeZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:19.648717+00:00
-- url     : https://prove2.me/theorems/289a32cf-d20d-5f5a-9c82-9616867bebf1
-- title:
--   Det Gram Rat One Ne Zero
-- statement:
--   Definitions and structural lemmas for Det Gram Rat One Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetGramRatOneNeZero.lean

import Mathlib
import Definitions.hex_ea.hex_51.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SelfReciprocalLocalField
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsInfiniteDecomp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans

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
namespace GlobalTheory.TraceClasses
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (P : SelfRecip E r)
instance : Module.Finite (maximalRealSubfield E) (Fld P) := Module.Finite.trans E (Fld P)
instance : Field (plus P) := (Subalgebra.isField_of_algebraic (plus P)).toField
instance : NumberField (Fld P) := NumberField.of_module_finite E (Fld P)
instance : NumberField (plus P) := NumberField.of_module_finite (maximalRealSubfield E) (plus P)
section Imaginary
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ)
include h0 hθ
variable (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
end Imaginary
section Gram
variable (B : Module.Basis (Fin r) E (Fld P)) (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k]
def gram (x : k ⊗[(maximalRealSubfield E)] plus P) : Matrix (Fin r) (Fin r) (k ⊗[(maximalRealSubfield E)] E) :=
  Matrix.of fun i j => traceForm P k x (1 ⊗ₜ B i) (1 ⊗ₜ B j)
def gramRat (t : plus P) : Matrix (Fin r) (Fin r) E :=
  Matrix.of fun i j => Algebra.trace E (Fld P) (t * B i * invol P (B j))
variable {B} {b : Module.Basis (Fin r) (maximalRealSubfield E) (plus P)} (hB : ∀ i, B i = b i)
include hB
end Gram
section Congr
variable {G G' : Matrix (Fin r) (Fin r) E}
end Congr
def unitOf (k : Type) [CommRing k] [Algebra (maximalRealSubfield E) k] : (plus P)ˣ →* (k ⊗[(maximalRealSubfield E)] plus P)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : plus P →ₐ[(maximalRealSubfield E)] k ⊗[(maximalRealSubfield E)] plus P).toMonoidHom
section Main
variable {θ : E} (h0 : θ ≠ 0) (hθ : IsCMField.complexConj E θ = -θ) {d : plus P}
  (hd : (d : Fld P) = algebraMap E _ θ * algebraMap E _ θ)
include h0 hθ
include hd
end Main
end GlobalTheory.TraceClasses
end


