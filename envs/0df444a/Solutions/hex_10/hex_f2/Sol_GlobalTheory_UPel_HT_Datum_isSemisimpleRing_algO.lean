-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.isSemisimpleRing_algO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T23:12:28.393146+00:00
-- url     : https://prove2.me/submissions/a670c181-b638-439e-b204-94cbc7047047

import Mathlib
import Definitions.hex_1a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerAlgO
import Definitions.hex_cb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLattice
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_e7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSimpleRingOfIsSemisimpleRing
import Theorems.hex_c9.hex_5b.Thm_GlobalTheory_UPel_HT_Datum_exists_form
import Theorems.hex_ce.hex_6f.Thm_GlobalTheory_UPel_HT_Datum_isSemisimpleRing_algO_of_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (D : Datum p) : IsSemisimpleRing D.algO := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := D.exists_form
  exact D.isSemisimpleRing_algO_of_form φ h1 h2 h3 h4
end Datum
end GlobalTheory.UPel.HT
