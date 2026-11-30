-- Prove2me | solution 1 for GlobalTheory.IntegralityCompare.fnOf_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:34:50.094895+00:00
-- url     : https://prove2.me/submissions/9e88c3de-cd9b-4cd4-bdb9-aabd4b033567

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicFormFnInvIffTwistedSubstitutionMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntegralityCompare
open MvPolynomial Formalism.L2.Forms
namespace GlobalTheory.IntegralityCompare
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (G : ι → Matrix (Fin n) (Fin n) ℂ) (s : ι → ℤ)
    (A : ι → Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) (y : Frames G) :
    fnOf G s A P y = (∏ τ, (A τ * y.1 τ).det ^ s τ) *
      eval (fun x : ι × Fin n × Fin n => (A x.1 * y.1 x.1) x.2.1 x.2.2) P := rfl
end GlobalTheory.IntegralityCompare
