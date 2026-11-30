-- Prove2me | solution 1 for GlobalTheory.ResTr.sum_gl1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:51:00.564247+00:00
-- url     : https://prove2.me/submissions/c9a93402-17e1-45e5-ab69-223efbc5df1a

import Mathlib
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesKillsAvg
import Definitions.hex_3f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceMirabolicDetAverageEqHarishChandraRestricti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.MirAvg Polynomial
open GlobalTheory GlobalTheory.ResTr
variable {g : ℕ} [Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
namespace GlobalTheory.ResTr
theorem _root_.solution (M : Mt g 1) (d : (ZMod g)ˣ) (hM : M.det = d) (F : (ZMod g)ˣ → ℂ) :
    (∑ x : Gn g 1, if M = (x : Mt g 1) then F (Matrix.GeneralLinearGroup.det x) else 0) = F d := by
  have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).2 (by rw [hM]; exact d.isUnit)
  have key : ∀ x : Gn g 1, (M = (x : Mt g 1)) ↔ x = hU.unit := by
    intro x
    rw [Units.ext_iff, IsUnit.unit_spec]
    exact eq_comm
  simp_rw [key]
  rw [Finset.sum_ite_eq' Finset.univ hU.unit, if_pos (Finset.mem_univ _)]
  congr 1
  ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, IsUnit.unit_spec, hM]
end GlobalTheory.ResTr
