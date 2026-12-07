-- Prove2me | solution 2 for PositivityTheory.Rg.Rsw.L.LGenK.det_prod_transvec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:48:22.904484+00:00
-- url     : https://prove2.me/submissions/f2b70baf-9d79-43f4-862e-bca8f0f10266

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
theorem solution {K : Type} [CommRing K] (L : List (TransvectionStruct n K)) :
    (L.map TransvectionStruct.toMatrix).prod.det = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
