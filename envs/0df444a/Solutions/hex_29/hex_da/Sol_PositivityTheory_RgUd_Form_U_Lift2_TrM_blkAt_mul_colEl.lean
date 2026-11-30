-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.U.Lift2.TrM.blkAt_mul_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:11:29.656183+00:00
-- url     : https://prove2.me/submissions/4d182bf6-8f17-42a5-aa39-86a7467a5dbf

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_6a.hex_37.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_SmoothColumnLifts_FinSumFinEquivSymmEq
import Theorems.hex_c1.hex_a3.Thm_P2M_PositivityTheory_RgUd_Form_U_Lift2_TrM_blkAt_glEmb__2754a1f94ad3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir PositivityTheory.RgUd.Form
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U PositivityTheory.RgUd.Form.U.Lift2 PositivityTheory.RgUd.Form.U.Lift2.TrM
variable {k : Type} [Field k]
namespace PositivityTheory.RgUd.Form.U.Lift2.TrM
theorem _root_.solution (m N : ℕ) (h : m + 2 ≤ N) (h' : m + 1 ≤ N) (g : GL (Fin (m + 1)) k)
    (x : Fin (m + 1) → k) :
    blkAt k (m + 1) N h' g * colEl k m N h x =
      colEl k m N h ((g : Matrix (Fin (m + 1)) (Fin (m + 1)) k) *ᵥ x) * blkAt k (m + 1) N h' g := by
  rw [blkAt_glEmb' m N h h', colEl, colEl, ← map_mul, ← map_mul, glEmb_mul_unip']
  rfl
end PositivityTheory.RgUd.Form.U.Lift2.TrM
