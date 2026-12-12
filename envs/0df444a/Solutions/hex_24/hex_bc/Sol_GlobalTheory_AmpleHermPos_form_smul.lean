-- Prove2me | solution 1 for GlobalTheory.AmpleHermPos.form_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:02:47.770489+00:00
-- url     : https://prove2.me/submissions/552265fb-2451-4c48-8f38-1d19049b12c7

import Mathlib
import Definitions.hex_87.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_StepsNonvacuous
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_30.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPullEqOfLbIsoPow
import Definitions.hex_5a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomOfLinearScalingHermForm
import Definitions.hex_c4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowEqThetaLevelChar
import Definitions.hex_3f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ReFormPosOfThetaNeZero
import Definitions.hex_62.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFderivEqZero
import Definitions.hex_e7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppellHumbertFactorOfHermitian
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleHermPos
open Complex Matrix
open CubeValues SymmetricSemicharacter ComplexPoints AffinePointValues AnalyticHom
variable {g : ℕ}
namespace GlobalTheory.AmpleHermPos
theorem _root_.solution (c : ℝ) (Hm : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ) :
    z ⬝ᵥ ((c : ℂ) • Hm).mulVec (star w) = c * (z ⬝ᵥ Hm.mulVec (star w)) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
end GlobalTheory.AmpleHermPos
