-- Prove2me | Definitions.hex_a0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCompactActionDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCompactActionDerivative
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T06:07:21.404237+00:00
-- url     : https://prove2.me/theorems/a0e701d3-32bb-50c1-8d05-12f5b09841fe
-- title:
--   Tensor Compact Action Derivative
-- statement:
--   Definitions and structural lemmas for Tensor Compact Action Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCompactActionDerivative.lean

import Definitions.hex_68.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Tpr
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PosPartUnitaryMul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WignerGL GlobalTheory.WigAlg Formalism.REAL
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.WigSep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def evAt (π : CuspSub E a) (g : GA E a) : π.V →ₗ[ℂ] ℂ :=
  (LinearMap.proj g).comp ((Sm E a).subtype.comp π.V.subtype)
def ell (π : CuspSub E a) (Ξ : AlgRep E a) (g : GA E a) (i : Fin Ξ.d) :
    Module.Dual ℂ (π.V ⊗[ℂ] (Fin Ξ.d → ℂ)) :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map (evAt π g) (LinearMap.proj i))
end GlobalTheory.WigSep
namespace GlobalTheory.WigSep
end GlobalTheory.WigSep
end


