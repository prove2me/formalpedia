-- Prove2me | solution 1 for GlobalTheory.OneFunctional.FockTensor.fockOne_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:10:26.413125+00:00
-- url     : https://prove2.me/submissions/6b677478-1a74-4cdc-9f67-47ece4b2c70f

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPiTensorMvPolynomialProdEquiv
import Definitions.hex_6b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum Kronecker Matrix
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.FockTensor
namespace GlobalTheory.OneFunctional.FockTensor
theorem _root_.solution (a b : ℕ) (α β : ℤ) (h : U a) (g : U b) (f : MvPolynomial (Fin b × Fin a) ℂ) :
    fockOne a b α β (h, g) f =
      ((detU a h ^ α * detU b g ^ β : ℂˣ) : ℂ) • Formalism.GradedWeylDivisibility.sub (g.1 ⊗ₖ (star h.1)ᵀ)ᵀ f := rfl
end GlobalTheory.OneFunctional.FockTensor
