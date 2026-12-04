-- Prove2me | solution 1 for GlobalTheory.CM.exists_polAV_isPowGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:41.087574+00:00
-- url     : https://prove2.me/submissions/8457f540-ecc2-480f-bd62-54f7a0ae2aa7

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothIsMultiplicative
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_2d.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BoxPowerBasic
import Definitions.hex_38.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PowObjSmoothOfRelativeDimensionMul
import Definitions.hex_c7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RelAmplePowObjBoxLB
import Definitions.hex_a7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePower
import Theorems.hex_45.hex_cb.Thm_GlobalTheory_BoxPower_boxPower_basic
import Theorems.hex_97.hex_9d.Thm_GlobalTheory_PowGrp_powers
import Theorems.hex_a7.hex_73.Thm_GlobalTheory_kTriv_boxLB
import Theorems.hex_92.hex_43.Thm_GlobalTheory_powObj_smoothOfRelativeDimension_mul
import Theorems.hex_42.hex_fd.Thm_GlobalTheory_relAmple_powObj_boxLB
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CM
namespace GlobalTheory.CM
theorem _root_.solution : ∀ (R : Type) [CommRing R] (P : Out.PolAV (Sp R)) (n : ℕ), ∃ (Q : Out.PolAV (Sp R)) (_ : Out.IsPowGrp Q.A P.A n), Q.g = n * P.g := by
  intro R _ P n
  have := P.isAb.comm
  obtain ⟨hL, hS, hr⟩ := BoxPower.boxPower_basic R P n
  obtain ⟨rig, hrig⟩ := P.rigid
  exact ⟨{ A := Out.powObj P.A n
           isAb := (PowGrp.powers _ _ _ n (Out.powIsPowGrp P.A n)).2.2.2.1 P.isAb
           g := n * P.g
           smoothDim := powObj_smoothOfRelativeDimension_mul _ _ _ n P.smoothDim
           L := Out.boxLB P.L (Out.powPr P.A (n := n))
           isLB := hL
           rigid := ⟨_, hr rig hrig⟩
           sym := hS
           ample := relAmple_powObj_boxLB R P n
           ktriv := kTriv_boxLB _ (Out.powObj P.A n) P.A n (Out.powIsPowGrp P.A n) P.L P.isLB P.ktriv },
    Out.powIsPowGrp P.A n, rfl⟩
end GlobalTheory.CM
