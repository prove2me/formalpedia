-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.mem_cubicRoots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:35:19.417101+00:00
-- url     : https://prove2.me/submissions/b3ca29e9-8548-4842-aaa4-37f58f9323ab

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {k : Type*} [Field k] [DecidableEq k]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {a b c d t : k} (ha : a ≠ 0) (h : a * t ^ 3 + b * t ^ 2 + c * t + d = 0) :
    t ∈ cubicRoots a b c d := by
  unfold cubicRoots
  rw [Multiset.mem_toFinset, mem_roots']
  refine ⟨fun h0 => ?_, by simp [h]⟩
  have := congrArg natDegree h0
  rw [natDegree_cubic ha, natDegree_zero] at this
  exact absurd this (by norm_num)
end GroundTheory.Arith.Abelian
