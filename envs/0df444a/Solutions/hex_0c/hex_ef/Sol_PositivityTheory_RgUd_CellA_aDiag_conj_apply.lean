-- Prove2me | solution 1 for PositivityTheory.RgUd.CellA.aDiag_conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:07:49.264227+00:00
-- url     : https://prove2.me/submissions/6761c234-e1c3-4c15-941d-f39081bffbc5

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Theorems.hex_32.hex_44.Thm_PositivityTheory_RgUd_CellA_aDiag_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {r m : ℕ}
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.CellA
theorem _root_.solution (N n : ℕ) (z : kˣ) (u : GL (Fin N) k) (i j : Fin N) :
    ((aDiag k N n z * u * (aDiag k N n z)⁻¹ : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j =
      (if (i : ℕ) < n then (z : k) else 1) * (u : Matrix (Fin N) (Fin N) k) i j *
        (if (j : ℕ) < n then ((z⁻¹ : kˣ) : k) else 1) := by
  rw [aDiag_inv, Units.val_mul, Units.val_mul]
  show (diagonal (fun i : Fin N => if (i : ℕ) < n then (z : k) else 1) * (u : Matrix (Fin N) (Fin N) k) *
    diagonal (fun i : Fin N => if (i : ℕ) < n then ((z⁻¹ : kˣ) : k) else 1)) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
end PositivityTheory.RgUd.CellA
