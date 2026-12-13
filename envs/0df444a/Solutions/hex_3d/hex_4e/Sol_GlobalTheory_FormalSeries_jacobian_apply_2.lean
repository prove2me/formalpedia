-- Prove2me | solution 2 for GlobalTheory.FormalSeries.jacobian_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:39.774911+00:00
-- url     : https://prove2.me/submissions/6cb042ae-6e6c-489d-ae55-497d6142642d

import Mathlib
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.FormalSeries
open MvPowerSeries
variable {σ τ υ R S : Type*} [CommRing R] [CommRing S]
theorem solution (f : τ → MvPowerSeries σ R) (i : τ) (j : σ) :
    jacobian f i j = coeff (Finsupp.single j 1) (f i) := by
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
  | (try unfold jacobian; try unfold coeff; try unfold Finsupp.single; first | rfl | simp_all | ring | omega | grind | aesop)
