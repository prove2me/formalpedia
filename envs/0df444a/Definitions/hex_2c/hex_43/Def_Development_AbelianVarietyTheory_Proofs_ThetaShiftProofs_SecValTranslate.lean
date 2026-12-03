-- Prove2me | Definitions.hex_2c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValTranslate
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:46:05.511761+00:00
-- url     : https://prove2.me/theorems/2c431ba5-400c-52f6-a1ad-0a904630ff27
-- title:
--   Sec Val Translate
-- statement:
--   Definitions and structural lemmas for Sec Val Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/SecValTranslate.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Theorems.hex_c3.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_TF_hom
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
namespace GlobalTheory.TranslateShift
open CubeValues SymmetricSemicharacter EigenNorm FrameValue TwistedTheta ConstFam Out DVR
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
theorem tf_hom : (TF (R := ℂ) ℂ).hom = 𝟙 (Sp ℂ) := by
  have e : toF (R := ℂ) ℂ = RingHom.id ℂ :=
    RingHom.ext fun x => (IsScalarTower.algebraMap_apply ℂ (FractionRing ℂ) ℂ x).symm
  rw [TF_hom, e]
  exact Spec.map_id _
def basePt : 𝟙_ (Over (Sp ℂ)) ⟶ TF (R := ℂ) ℂ := Over.homMk (𝟙 (Sp ℂ)) ((Category.id_comp _).trans tf_hom)
variable (D : DegPre ℂ)
def sect : D.P.A ⟶ DegPre.BF D ℂ := lift (toUnit _ ≫ basePt) (𝟙 _)
variable {D} {g : ℕ} {u : HolUnif D.P.A D.P.L g}
def phiLift (c c' bt z : Fin g → ℂ) : Fin 4 ⊕ Fin 4 → Fin g → ℂ :=
  Sum.elim ![z, z + c', c', 0] ![z + bt, z + bt + c, c, 0]
variable {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
end GlobalTheory.TranslateShift


