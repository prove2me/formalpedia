-- Prove2me | solution 2 for Formalism.MainNotions.Inhab.kapISet_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:57:52.09689+00:00
-- url     : https://prove2.me/submissions/8c8fc24b-329a-4450-9ea3-f543916e5865

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_ae.hex_78.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmKap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.G
theorem solution {D : D7} (L : SizeData₂ D) (K : Consts) (p n' : ℕ) (TT : Finset (Fin n')) (a b : Fin n' → ℤ) :
    kapISet L K p n' TT a b = kapSetV D.R L.sc L.Sc K p n' TT a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
