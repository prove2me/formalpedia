-- Prove2me | solution 2 for Formalism.CohomologicalDescent.LC.lc_c_filter_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:48:14.692645+00:00
-- url     : https://prove2.me/submissions/81eccb05-2522-424c-b735-ad22bcea423a

import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_cb.hex_95.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PermutationWeightInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
theorem solution {A : Type*} [AddCommMonoid A] {n : ℕ} (f : Fin n → A) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < 0), f i = 0 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
