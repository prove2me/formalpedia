-- Prove2me | solution 3 for GlobalTheory.CompanionTheory.IwahoriUDL.ex_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:50.658637+00:00
-- url     : https://prove2.me/submissions/b23390fc-f3b4-40e8-a016-b15078828074

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUdlOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwahoriUDL
open Matrix
variable {R : Type*} [CommRing R]
theorem solution {n : ℕ} (i : Fin n) : ex n (Sum.inl i) = i.castSucc := by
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
  | (try unfold Sum.inl; try unfold i.castSucc; first | rfl | omega | ring | norm_num | simp_all | grind)
