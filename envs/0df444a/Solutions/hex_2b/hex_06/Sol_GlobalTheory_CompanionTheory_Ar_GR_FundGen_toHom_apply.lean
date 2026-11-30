-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.FundGen.toHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:14:43.128854+00:00
-- url     : https://prove2.me/submissions/064efd82-97ec-4146-9c58-dba396af619d

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.FundGen
namespace GlobalTheory.CompanionTheory.Ar.GR.FundGen
theorem _root_.solution {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C] (hv : v.Integers R) {p : ℕ} (hp : v (p : C) < 1) (F : Type) [Field F]
    (σ : MulChar F R) (hσ : ∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) (a : F) :
    toHom v R hv hp F σ hσ a = Ideal.Quotient.mk _ (σ a) := rfl
end GlobalTheory.CompanionTheory.Ar.GR.FundGen
