-- Prove2me | solution 1 for GlobalTheory.LevelsOrbits.FOrb_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:19:07.788245+00:00
-- url     : https://prove2.me/submissions/69ff1b77-c184-40df-80d1-08a4001f69f2

import Mathlib
import Definitions.hex_53.hex_8d.Def_Formalism_LocalToGlobal_CharacterGerms_ValuationChoiceHypothesis
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CyclicSolvable
import Definitions.hex_ae.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSums
import Theorems.hex_db.hex_b8.Thm_GlobalTheory_LevelsOrbits_pos_add
import Theorems.hex_a4.hex_43.Thm_GlobalTheory_LevelsOrbits_pos_mod
import Theorems.hex_d2.hex_7b.Thm_Formalism_BasicNotions_lpF_shift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.L2.DIV Formalism.BasicNotions Formalism.UnitaryBoundIntegral
open GlobalTheory GlobalTheory.LevelsOrbits
namespace GlobalTheory.LevelsOrbits
theorem _root_.solution (N : NumDatum) (j l : ℕ) (z : RPl N.R) (c : ZMod (N.ordP l)) :
    N.FOrb j l (N.pos l z c.val) = N.FOrb j l z := by
  unfold NumDatum.FOrb
  rw [← lpF_shift l (N.ordP l) (fun s => ((N.R.k : ℝ) - 1) * N.w j (N.pos l z s.val)) c]
  congr 1
  funext s
  rw [pos_add, ZMod.val_add, pos_mod, add_comm]
end GlobalTheory.LevelsOrbits
