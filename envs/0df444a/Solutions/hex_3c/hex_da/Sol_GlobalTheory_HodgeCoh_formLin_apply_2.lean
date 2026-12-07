-- Prove2me | solution 2 for GlobalTheory.HodgeCoh.formLin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:37.144227+00:00
-- url     : https://prove2.me/submissions/6dbcc397-d4b0-49fe-a169-4b3089a04ca0

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CechDR
variable (k B B' : Type) [CommRing k] [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B B'] [IsScalarTower k B B']
theorem solution {j : ℕ} (x : Om k B j) :
    formLin k B B' j x = (semiHom_algebraMap k B B').mOm j x := by 
  rfl
