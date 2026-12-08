-- Prove2me | solution 3 for GlobalTheory.PhiGam.GmultAdd.map_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:46:22.252392+00:00
-- url     : https://prove2.me/submissions/5eff0922-e1e0-4d8a-84e9-b438fa8ed57f

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.GmultAdd
variable {k U : Type} [Field k] [AddCommGroup U] [Module k U]
theorem solution (S : Submodule k U) : S.map S.mkQ = ⊥ := by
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
  | (try unfold S.map; try unfold S.mkQ; first | rfl | simp_all | ring | omega | grind | aesop)
