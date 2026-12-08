-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.tg_mul_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:31:33.255436+00:00
-- url     : https://prove2.me/submissions/6655a4e7-f6b4-47ae-ae84-2acb5cf0bdcb

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
theorem solution (a b : TG N) : (a * b).1 = triCoOf (upMat b.1 * upMat a.1) := by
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
  | (try unfold triCoOf; try unfold upMat; first | rfl | simp_all | ring | omega | grind | aesop)
