-- Prove2me | solution 1 for GlobalTheory.Mem.FieldsEx.mem_pow_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:00:18.305287+00:00
-- url     : https://prove2.me/submissions/14f3b835-0d21-4a46-b8a6-6d60e608f1f4

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_e4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateEmbApply
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeNormOfKummer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.FieldsEx
variable {E : Type} [Field E] [NumberField E] {h : ℕ}
namespace GlobalTheory.Mem.FieldsEx
theorem _root_.solution {𝔞 : Ideal (𝓞 E)} {γ : 𝓞 E} (h0 : γ ≠ 0) (hγ : 𝔞 ^ h = Ideal.span {γ}) :
    (γ : E) ∈ powIdealElts E h :=
  ⟨by exact_mod_cast h0, 𝔞, by
    rw [← FractionalIdeal.coeIdeal_pow, hγ, FractionalIdeal.coeIdeal_span_singleton]⟩
end GlobalTheory.Mem.FieldsEx
