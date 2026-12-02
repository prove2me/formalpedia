-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.binK_coeff_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:20:15.800932+00:00
-- url     : https://prove2.me/submissions/2f3a280d-797c-47a1-97b1-1fa140f64150

import Definitions.hex_a5.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_PhiPair
import Definitions.hex_9a.hex_8d.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_BinMatNatDegreeLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Polynomial Finset Formalism.GM
variable (K : Type) [Field K] [CharZero K]
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (k : ℕ) : (binK K k).coeff k = ((k.factorial : K))⁻¹ := by
  unfold binK
  rw [coeff_C_mul]
  have h := (monic_descPochhammer K k).coeff_natDegree
  rw [descPochhammer_natDegree] at h
  rw [h, mul_one]
end Formalism.MainNotions.G.GramWindowAlt
