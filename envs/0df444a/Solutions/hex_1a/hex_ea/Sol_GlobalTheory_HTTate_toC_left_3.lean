-- Prove2me | solution 3 for GlobalTheory.HTTate.toC_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:02:17.827341+00:00
-- url     : https://prove2.me/submissions/4e8020ca-dccf-4da9-b0e1-f7740a118bac

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_fb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardAbelianVarietyTorsionSepClosed
import Definitions.hex_6f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTateIsoOfPeriods
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_ca.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeToPTateSimilitudeComplexTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTTate
theorem solution {k : Type} [Field k] (j : ℂ →+* k) : (toC j).left = spMap j := by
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
  | (try unfold toC; try unfold left; try unfold spMap; first | rfl | ring | abel | norm_num | simp_all | grind)
