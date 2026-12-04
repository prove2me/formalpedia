-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.algTrace_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:33:04.894952+00:00
-- url     : https://prove2.me/submissions/90f1c967-63c0-45c7-a50f-7f33887632ae

import Mathlib
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_CoeEqAlgebraMapZeroEquiv
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Theorems.hex_08.hex_47.Thm_GlobalTheory_HodgeCoh_projTrace_of_isBaseChange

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
variable (B B' : Type*) [CommRing B] [CommRing B'] [Algebra B B'] [Module.Finite B B']
  [Module.Projective B B']
variable {B B'}
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {C C' : Type*} [CommRing C] [CommRing C'] [Algebra B C]
    [Algebra C C'] [Algebra B' C'] [Algebra B C'] [IsScalarTower B C C'] [IsScalarTower B B' C']
    [Module.Finite C C'] [Module.Projective C C'] [h : Algebra.IsPushout B C B' C'] (b : B') :
    algTrace C C' (algebraMap B' C' b) = algebraMap B C (algTrace B B' b) :=
  projTrace_of_isBaseChange h.out _ _ fun x ↦ (map_mul (algebraMap B' C') b x).symm
end GlobalTheory.HodgeCoh
