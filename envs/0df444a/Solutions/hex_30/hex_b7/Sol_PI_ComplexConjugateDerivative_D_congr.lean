-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.D_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:51:46.963805+00:00
-- url     : https://prove2.me/submissions/3afa513d-bce0-4b86-bcff-c2c49652a671

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Theorems.hex_cc.hex_e2.Thm_PI_ComplexConjugateDerivative_D_eq
import Theorems.hex_24.hex_da.Thm_PI_ComplexConjugateDerivative_cv_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
variable {k r : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution {b : Bool} {X g : B.Mat k r} {f₁ f₂ : B.Mat k r → E}
    (h : ∀ y ∈ B.GV k r, f₁ y = f₂ y) (hg : g ∈ B.GV k r) (hX : B.inLie k r X) :
    D b X f₁ g = D b X f₂ g := by
  rw [D_eq, D_eq]
  congr 1
  funext t
  exact h _ (cv_mem hg hX t)
end PI.ComplexConjugateDerivative
