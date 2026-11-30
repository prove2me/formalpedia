-- Prove2me | solution 1 for GroundTheory.FunctionField.Place.LiesOver.deg_mul_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:11:43.678627+00:00
-- url     : https://prove2.me/submissions/03b1e36e-593e-469a-be1d-d2d6ac661aba

import Mathlib
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_45.hex_dc.Def_GroundTheory_FunctionField_PlaceAbove
import Theorems.hex_ff.hex_5a.Thm_GroundTheory_FunctionField_Place_LiesOver_isScalarTower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.FunctionField
open GroundTheory.FunctionField.Place
variable {k K K' : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']
variable [IsFunctionField k K]
variable [IsFunctionField k K']
omit [IsFunctionField k K']
namespace GroundTheory.FunctionField.Place
namespace LiesOver
theorem _root_.solution {w : Place k K'} {v : Place k K} (h : w.LiesOver v) :
    letI := h.algebra
    letI := h.isLocalHom
    v.deg * Module.finrank v.ResidueField w.ResidueField = w.deg := by
  let := h.algebra
  have := h.isLocalHom
  have := h.isScalarTower
  exact Module.finrank_mul_finrank k v.ResidueField w.ResidueField
end LiesOver
end GroundTheory.FunctionField.Place
