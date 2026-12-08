-- Prove2me | solution 3 for GlobalTheory.CM.ActRight.bar_bar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:51:21.824105+00:00
-- url     : https://prove2.me/submissions/311dfd57-3e7b-4fc5-bf94-c6fd57f34e12

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingSmulRightConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.ActRight
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (H : Host E) (s : 𝓞 E) : H.bar (H.bar s) = s := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold H.bar; first | rfl | ring | abel | norm_num | simp_all | grind)
