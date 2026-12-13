-- Prove2me | solution 2 for DeGiorgi.matMulE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:01:00.767302+00:00
-- url     : https://prove2.me/submissions/a3e6e3d8-b88f-43ce-97e6-3f10a203edc9

import Mathlib
import Definitions.hex_11.hex_84.Def_DeGiorgi_Foundations
import Definitions.hex_40.hex_94.Def_DeGiorgi_EllipticCoefficients
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open DeGiorgi
theorem solution {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (ξ : AmbientSpace d) (i : Fin d) :
    matMulE M ξ i = Matrix.mulVec M ξ.ofLp i := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold matMulE; try unfold Matrix.mulVec; try unfold ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
