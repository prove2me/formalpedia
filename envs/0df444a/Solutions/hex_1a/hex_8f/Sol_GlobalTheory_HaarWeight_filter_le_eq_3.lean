-- Prove2me | solution 3 for GlobalTheory.HaarWeight.filter_le_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:35.303485+00:00
-- url     : https://prove2.me/submissions/01edaf2d-d0cc-4384-8959-bc2648c8765f

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_41.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramInvariantPowLeHaarWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Finset
open GlobalTheory GlobalTheory.HaarWeight
theorem solution {p : ℕ} (a : Fin p) :
    (univ.filter fun b : Fin p => b ≤ a) = univ.filter fun b : Fin p => b.1 < a.1 + 1 := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
