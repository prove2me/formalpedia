-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.FundGen.toHom_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:23:06.446347+00:00
-- url     : https://prove2.me/submissions/01a16e27-1991-4f03-b41b-bb51d099b262

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Theorems.hex_e5.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_mIdeal_ne_top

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
    (σ : MulChar F R) (hσ : ∀ a b, σ (a + b) - σ a - σ b ∈ Ideal.span {(p : R)}) :
    Function.Injective (toHom v R hv hp F σ hσ) := by
  have : Nontrivial (R ⧸ mIdeal v R hv) := Ideal.Quotient.nontrivial_iff.2 (mIdeal_ne_top v R hv)
  exact (toHom v R hv hp F σ hσ).injective
end GlobalTheory.CompanionTheory.Ar.GR.FundGen
