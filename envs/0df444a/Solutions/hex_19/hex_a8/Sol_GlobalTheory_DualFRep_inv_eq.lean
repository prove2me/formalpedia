-- Prove2me | solution 1 for GlobalTheory.DualFRep.inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:38:28.913131+00:00
-- url     : https://prove2.me/submissions/30ab14c5-9089-4791-80d9-df7b27973eec

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsFRepDualStandardUnitaryRep
import Theorems.hex_8c.hex_9b.Thm_GlobalTheory_DualFRep_left_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory
open GlobalTheory.DualFRep
variable {n : ℕ}
namespace GlobalTheory.DualFRep
theorem _root_.solution {H g : Matrix (Fin n) (Fin n) ℂ} (h2 : H * H = 1) (hg : gᴴ * H * g = H) :
    g⁻¹ = H * gᴴ * H :=
  Matrix.inv_eq_left_inv (left_inv h2 hg)
end GlobalTheory.DualFRep
