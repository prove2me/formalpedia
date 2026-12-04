-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.closed_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:43:49.721762+00:00
-- url     : https://prove2.me/submissions/75206d43-f93b-4765-9fbb-c1b114601a86

import Definitions.hex_d1.hex_83.Def_Formalism_PieriBlockIdeals_StatementLR
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f1.hex_ff.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightMemWZero
import Theorems.hex_9d.hex_ad.Thm_Formalism_CohomologicalDescent_LR_idx_surj
import Theorems.hex_8b.hex_0c.Thm_Formalism_CohomologicalDescent_LR_closed_of_der


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (p q w : ℕ) (lam2 : Fin q → ℕ) (U : Submodule ℚ (VQ p q w lam2))
    (hU : ∀ a b, ∀ x ∈ U, EV p q w lam2 a b x ∈ U) :
    RowDivClosed (U.map (dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)).subtype) := by
  intro a b k
  refine closed_of_der a b _ ?_ k
  obtain ⟨a', rfl⟩ := idx_surj p q a
  obtain ⟨b', rfl⟩ := idx_surj p q b
  rintro f ⟨x, hx, rfl⟩
  exact ⟨EV p q w lam2 a' b' x, hU a' b' x hx, rfl⟩
end Formalism.CohomologicalDescent.LR
