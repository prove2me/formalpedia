-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.unit_clause_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:34:35.947042+00:00
-- url     : https://prove2.me/submissions/d70bc360-41d2-44be-bdf7-55af077f0e35

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : UnitClause := by
  intro O V _ _ _ Del l D η e a v hη hD h
  obtain ⟨u, rfl⟩ := hη
  have h1 : l ^ (e + a) • v = (↑u⁻¹ : O) • ((l ^ e * D) • v) := by
    rw [smul_smul, hD]
    congr 1
    calc l ^ (e + a) = (↑u⁻¹ * ↑u) * (l ^ e * l ^ a) := by rw [Units.inv_mul, one_mul, pow_add]
      _ = _ := by ring
  rw [h1]; exact Del.smul_mem _ h
end Formalism.CohomologicalDescent.BinaryFormsExample
