-- Prove2me | solution 2 for GlobalTheory.CM.ActRight.bar_bar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:30.035625+00:00
-- url     : https://prove2.me/submissions/3e73b928-5cf4-4faf-9c0d-86871bbf7d4e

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
