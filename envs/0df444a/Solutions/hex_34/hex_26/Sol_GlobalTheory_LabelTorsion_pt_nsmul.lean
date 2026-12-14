-- Prove2me | solution 1 for GlobalTheory.LabelTorsion.pt_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:32:51.939666+00:00
-- url     : https://prove2.me/submissions/730fafaf-538b-4735-84c2-9a66f6a95f79

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFramesOnUniformisedModelFibre
import Definitions.hex_ed.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedPointOverLabelPowRNEqOne
import Theorems.hex_51.hex_f1.Thm_GlobalTheory_NestQVal_pt_nsmul
import Theorems.hex_85.hex_e8.Thm_GlobalTheory_ThetaReal_pt_nsmul
import Theorems.hex_3a.hex_32.Thm_GlobalTheory_ZH_WeightZeroUnit_pt_nsmul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LabelTorsion

theorem solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} (ρ : S.Real) (b : S.Gam)
    (n : ℕ) : ρ.pt (n • b) = ρ.pt b ^ n := by
  induction n with
  | zero =>
    rw [_root_.zero_nsmul, _root_.pow_zero]
    have h := ρ.pt_add 0 0
    rw [_root_.add_zero] at h
    exact _root_.mul_left_cancel (h.symm.trans (_root_.mul_one (ρ.pt 0)).symm)
  | succ n ih =>
    rw [_root_.succ_nsmul, ρ.pt_add, ih]
    exact (_root_.pow_succ (ρ.pt b) n).symm
