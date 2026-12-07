-- Prove2me | solution 2 for UpperTheory.V.KT.Sx.face_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:47:01.207659+00:00
-- url     : https://prove2.me/submissions/d9b2b1a0-7710-456f-ac23-449dcd4cf9f8

import Definitions.hex_31.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulStrictMono
import Definitions.hex_97.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConvexNerveComplexes_NerveFaceClosed
import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Theorems.hex_bd.hex_dd.Thm_UpperTheory_V_KH_Chain_face_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
variable (L N)
variable {L N}
variable (L N)
variable {L N}
theorem solution (p : ℕ) (i : Fin (p + 2)) (g : Gm L N) (t : Sx L N (p + 1)) :
    Sx.face L N p i (g • t) = g • Sx.face L N p i t := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
