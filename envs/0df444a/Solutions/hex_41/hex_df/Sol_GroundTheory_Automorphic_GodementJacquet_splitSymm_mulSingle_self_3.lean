-- Prove2me | solution 3 for GroundTheory.Automorphic.GodementJacquet.splitSymm_mulSingle_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:34:09.626746+00:00
-- url     : https://prove2.me/submissions/1b7fd0d0-4d47-421d-842b-46c7216c2be1

import Mathlib
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
import Definitions.hex_86.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviMulti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure Parabolic
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
universe uF u w
variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a : ι}
theorem solution (c : GL (Fin (d a)) F) :
    splitSymm d a c 1 = (Pi.mulSingle a c : ∀ i, GL (Fin (d i)) F) := by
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
