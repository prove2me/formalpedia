-- Prove2me | solution 2 for GlobalTheory.WH.PullCoc.gY_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:02:39.541491+00:00
-- url     : https://prove2.me/submissions/c17061a9-ec1e-4e27-b34f-d73c12605b31

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {F K K' : Type} [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K]
  [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K']
  {d : ℕ} (x : Fin (d + 1) → F)
theorem solution (j2 : K →ₐ[ℂ] K') (w w' : DR ℂ K) : gY j2 (w ⊗ₜ w') = mapDR ℂ K K' w * pr2L j2 w' := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
