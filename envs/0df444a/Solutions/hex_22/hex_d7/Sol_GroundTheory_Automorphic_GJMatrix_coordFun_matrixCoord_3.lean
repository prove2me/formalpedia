-- Prove2me | solution 3 for GroundTheory.Automorphic.GJMatrix.coordFun_matrixCoord
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:14:51.887495+00:00
-- url     : https://prove2.me/submissions/5886c121-9e89-4d97-8ea2-7796f581eb54

import Mathlib
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_bd.hex_4c.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixCoord
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding MeasureTheory Matrix
open scoped NumberField.AdeleRing
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
variable {K n}
theorem solution (Φ : Matrix (Fin n) (Fin n) 𝔸[K] → ℂ)
    (x : Matrix (Fin n) (Fin n) 𝔸[K]) : coordFun Φ (matrixCoord x) = Φ x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold coordFun; try unfold matrixCoord; first | rfl | omega | ring | norm_num | simp_all | grind)
