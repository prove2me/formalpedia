-- Prove2me | solution 1 for Formalism.CohomologicalDescent.Symmetrization.list_prod_map_eq_of_perm_pairwise_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:37:22.106418+00:00
-- url     : https://prove2.me/submissions/d17ed669-9ed4-420a-9e48-74dfd4fc8226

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
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution {A ι : Type*} [Monoid A] (φ : ι → A) (hφ : ∀ a b, Commute (φ a) (φ b))
    {l₁ l₂ : List ι} (h : l₁.Perm l₂) : (l₁.map φ).prod = (l₂.map φ).prod :=
  (h.map φ).prod_eq' (List.pairwise_of_forall_mem_list (fun a ha b hb => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.1 hb
    exact hφ x y))
end Formalism.CohomologicalDescent.Symmetrization
