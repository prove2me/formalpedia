-- Prove2me | solution 1 for AirrW2HexagonInvolutions.trivial_involutions_in_hexagon
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:30:12.820218+00:00
-- url     : https://prove2.me/submissions/7d718f82-640b-4eb9-8c1e-5e2f78398bfa

import Mathlib.Data.Real.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_42.hex_0c.Def_AirrW2HexagonInvolutions

open Matrix
open AirrW2HexagonInvolutions

theorem solution :
    ∃ Q : InvolutionQuad 1, momentM2 Q = 1 ∧ momentM3 Q = 1 ∧ InHexagon4 (momentM2 Q) (momentM3 Q) := by
  let Q : InvolutionQuad 1 := {
    T := fun _ => 1
    herm := fun _ => by simp
    invol := fun _ => by simp
  }
  refine ⟨Q, ?_, ?_, ?_⟩
  · unfold momentM2 normReTr Q
    simp
    norm_num
  · unfold momentM3 normReTr Q
    simp
    norm_num
  · unfold momentM2 momentM3 normReTr InHexagon4 Q
    simp
    norm_num
