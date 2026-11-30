-- Prove2me | solution 1 for Nikodym.LowerBound.sum_jetDim_compl_add_sum_jetDim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:44:55.053749+00:00
-- url     : https://prove2.me/submissions/db0ae60d-7c08-4152-94a7-ea1fb0da5132

import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
import Definitions.hex_ec.hex_a5.Def_Nikodym_LowerBound_Grid_OmittedConditions

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) (B₀ : Finset (Fin d → F)) (T : ℕ)
variable [DecidableEq (Fin d → F)]
namespace Nikodym.LowerBound
theorem _root_.solution :
    ∑ x ∈ B₀ᶜ, jetDim I (liftPt x) r + ∑ b ∈ B₀, jetDim I (liftPt b) r =
      ∑ x : Fin d → F, jetDim I (liftPt x) r :=
  Finset.sum_compl_add_sum B₀ _
end Nikodym.LowerBound
