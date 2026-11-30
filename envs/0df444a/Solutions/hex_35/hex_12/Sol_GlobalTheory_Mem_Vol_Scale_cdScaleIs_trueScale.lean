-- Prove2me | solution 1 for GlobalTheory.Mem.Vol.Scale.cdScaleIs_trueScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:25:31.205129+00:00
-- url     : https://prove2.me/submissions/2b3e306d-648f-48f8-9f2c-adef5a939e60

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_2c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Imports
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Theorems.hex_37.hex_97.Thm_GlobalTheory_Mem_Vol_Scale_exists_cdScaleIs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory NumberField GlobalTheory.Mem.Vol Matrix Topology
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Vol GlobalTheory.Mem.Vol.Scale
variable {n P Q : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.Mem.Vol.Scale
theorem _root_.solution : ∀ cd : CDHaar, CdScaleIs cd (trueScale cd) := by
  intro cd
  unfold trueScale
  rw [dif_pos (exists_cdScaleIs cd)]
  exact (Classical.choose_spec (exists_cdScaleIs cd)).2
end GlobalTheory.Mem.Vol.Scale
