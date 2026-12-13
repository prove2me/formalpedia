-- Prove2me | solution 2 for ThreeSum.ReportingHostPositiveBatch.through_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:18.95502+00:00
-- url     : https://prove2.me/submissions/5d55e5b8-1c54-48d8-957e-557e1c439e1f

import Mathlib
import Definitions.hex_06.hex_c0.Def_Submission_ThreeSum_ReportingHostPositive
import Definitions.hex_40.hex_c3.Def_Submission_ThreeSum_ReportingHostPositiveBatch
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostPositiveBatch
open Finset BlockForced StoredReporting GlobalEncoding LocalCoverBounds RawIncidences RawReporting
open ReportingHostPositive
set_option linter.unusedSectionVars false
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]
theorem solution {h J k : ℕ} (I : Finset (RawItem h J α β γ)) (w : Wanted h J α)
    (pres : List (List (Finset (Fin (512*h))))) (hk : k < J) : through I w pres hk 0 = [] := by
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
  | (try unfold through; try unfold pres; first | rfl | simp_all | ring | omega | grind | aesop)
