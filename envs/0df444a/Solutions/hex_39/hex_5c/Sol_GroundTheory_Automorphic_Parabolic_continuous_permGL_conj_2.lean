-- Prove2me | solution 2 for GroundTheory.Automorphic.Parabolic.continuous_permGL_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:54:02.306515+00:00
-- url     : https://prove2.me/submissions/6073cc3c-f650-4a52-b907-a3f1531d1c42

import Mathlib
import Definitions.hex_c5.hex_64.Def_GroundTheory_AutomorphicForms_GeometricLemmaCompact
import Definitions.hex_1c.hex_4e.Def_GroundTheory_AutomorphicForms_GeometricLemmaAverage
import Definitions.hex_c4.hex_92.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellGroups
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}
theorem solution (w : Equiv.Perm (Fin n)) :
    Continuous fun x : GL (Fin n) F => permGL F w * x * (permGL F w)⁻¹ := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
