-- Prove2me | solution 1 for GlobalTheory.Sl2Ad.form_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:24.573945+00:00
-- url     : https://prove2.me/submissions/fa23700c-3761-4b7d-b816-2d0e729f4161

import Mathlib
import Definitions.hex_29.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordConjOfCoord
import Theorems.hex_0b.hex_7d.Thm_GlobalTheory_Sl2Ad_form_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.Sl2Ad
variable {K : Type*} [Field K]
namespace GlobalTheory.Sl2Ad
theorem _root_.solution {X Y : Matrix (Fin 2) (Fin 2) K} (hX : X.trace = 0) (hY : Y.trace = 0) :
    form (coord X) (coord Y) = (X * Y).trace := by
  rw [Matrix.trace_fin_two] at hX hY
  rw [form_apply]
  simp [coord, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination (X 0 0) * hY - (Y 1 1) * hX
end GlobalTheory.Sl2Ad
