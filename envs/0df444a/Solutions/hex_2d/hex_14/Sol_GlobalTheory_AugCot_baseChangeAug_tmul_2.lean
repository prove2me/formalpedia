-- Prove2me | solution 2 for GlobalTheory.AugCot.baseChangeAug_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:49.62132+00:00
-- url     : https://prove2.me/submissions/ac5e1f41-2136-40aa-a3f5-d36809831ddb

import Mathlib
import Definitions.hex_8d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FinrankOfIsStandardSmoothOfRelativeDimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory
open GlobalTheory.AugCot
variable {R R' A A' : Type*} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
  [Algebra R A] [Algebra R R'] [Algebra R' A'] [Algebra R A'] [IsScalarTower R R' A']
  {ε : A →ₐ[R] R} {ε' : A' →ₐ[R'] R'}
theorem solution (r : R') (a : A) :
    baseChangeAug R' ε (r ⊗ₜ a) = r * algebraMap R R' (ε a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
