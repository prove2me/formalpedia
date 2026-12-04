-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.pderiv_X_mul_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:40:02.938485+00:00
-- url     : https://prove2.me/submissions/73b48f18-0534-4fa8-8b1b-68483e0cbf3a

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution {σ : Type} [DecidableEq σ] {i j : σ} (h : i ≠ j) (P : MvPolynomial σ ℂ) :
    MvPolynomial.pderiv i (MvPolynomial.X j * P) = MvPolynomial.X j * MvPolynomial.pderiv i P := by
  rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, if_neg (Ne.symm h), smul_zero, add_zero,
    smul_eq_mul]
end Formalism.IndefR.Fock.Der
