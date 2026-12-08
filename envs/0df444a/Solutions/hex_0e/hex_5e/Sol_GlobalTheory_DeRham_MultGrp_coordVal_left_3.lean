-- Prove2me | solution 3 for GlobalTheory.DeRham.MultGrp.coordVal_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:20:13.873855+00:00
-- url     : https://prove2.me/submissions/69966060-f002-4795-a872-811be641ca9f

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_23.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormPrimNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.Diag MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham GlobalTheory.DeRham.MultGrp
variable {S : Scheme.{0}} {A A' : Type} [CommRing A] [CommRing A']
theorem solution {g : Sp A ⟶ S} (w : Over.mk g ⟶ Gm S) :
    coordVal w.left = charVal w (ULift.up 1) := by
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
  | (try unfold coordVal; try unfold w.left; try unfold charVal; first | rfl | ring | abel | norm_num | simp_all | grind)
