-- Prove2me | solution 2 for Formalism.IndefR.Eqv.upq_mat_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:33:37.567904+00:00
-- url     : https://prove2.me/submissions/03d01225-adb4-4aa6-bd47-3345fa0a27e6

import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {p q : ℕ} : UpqT.mat (1 : UpqT p q) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
