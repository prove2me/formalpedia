-- Prove2me | solution 2 for Formalism.IndefR.Eqv.mt_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:12:01.475382+00:00
-- url     : https://prove2.me/submissions/66525c8e-fe66-4ae3-be54-b741f7c2de8a

import Definitions.hex_d9.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThetaGrowthRatNorm
import Definitions.hex_53.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GrowthNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution (V : HSp D) : mt V 1 = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
