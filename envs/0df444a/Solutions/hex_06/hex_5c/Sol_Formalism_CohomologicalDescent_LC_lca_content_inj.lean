-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LC.lca_content_inj
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:19:41.408295+00:00
-- url     : https://prove2.me/submissions/2bdff457-c62d-4db0-9348-4a5c6602aedb

import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_4d.hex_c5.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PathEqOfContentSequence
import Definitions.hex_e3.hex_a6.Def_Formalism_PieriBlockIdeals_StatementLC
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LC
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
end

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
theorem _root_.solution {q : ℕ} (κ : Fin q → ℕ) (h : Antitone κ) {a b : Fin q}
    (e : (κ a : ℤ) - (a.val : ℤ) = (κ b : ℤ) - (b.val : ℤ)) : a = b  := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have h1 : κ b ≤ κ a := h hab.le
    have h2 : a.val < b.val := hab
    omega
  · exact hab
  · have h1 : κ a ≤ κ b := h hab.le
    have h2 : b.val < a.val := hab
    omega

