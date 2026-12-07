-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.IwahoriUDL.ex_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:16.953561+00:00
-- url     : https://prove2.me/submissions/26dfc5bd-9cfd-46d5-865b-7bf0131c2113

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
