-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.content_comp_perm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:06:06.501304+00:00
-- url     : https://prove2.me/submissions/46b8dbda-1857-49ea-854b-8632037d6ce8

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {ι : Type*} {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (g : Fin n → ι) (σ : Equiv.Perm (Fin n)) : cont (g ∘ σ) = cont g := by
  apply Subtype.ext
  change Finset.univ.val.map (g ∘ σ) = Finset.univ.val.map g
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
end Formalism.CohomologicalDescent.Symmetrization
