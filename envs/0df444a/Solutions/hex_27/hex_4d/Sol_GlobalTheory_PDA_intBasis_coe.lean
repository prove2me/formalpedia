-- Prove2me | solution 1 for GlobalTheory.PDA.intBasis_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:16:02.95613+00:00
-- url     : https://prove2.me/submissions/ebd2e656-1c7f-4be2-816e-d6e980154bef

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
open Polynomial TensorProduct
namespace GlobalTheory.PDA
theorem _root_.solution (n : ℕ) : (intBasis n : ℚ[X]) = ratBasis n :=
  Module.Basis.span_apply ratBasis_linearIndependent_int n ▸ rfl
end GlobalTheory.PDA
