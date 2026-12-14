-- Prove2me | solution 2 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_JPolyLeading_continuous_homog_66309537b3b8
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:46.928633+00:00
-- url     : https://prove2.me/submissions/5fd08ea7-2eab-4fb0-a98a-ed1c87024cf0

import Mathlib
import Definitions.hex_0c.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_JPolyLeading
import Definitions.hex_99.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PJQExpansion
import Definitions.hex_47.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PLevelOneQExpansion
import Definitions.hex_62.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PJPolyLeading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm GroundTheory.Global.Elliptic Polynomial Filter Topology
noncomputable section
theorem solution (Q : ℤ[X]) : Continuous (JPolyLeading.homog Q) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold JPolyLeading.homog; first | fun_prop | continuity | measurability | simp_all | aesop)
