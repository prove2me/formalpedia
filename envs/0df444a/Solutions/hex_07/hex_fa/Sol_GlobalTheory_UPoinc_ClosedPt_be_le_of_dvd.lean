-- Prove2me | solution 1 for GlobalTheory.UPoinc.ClosedPt.be_le_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T03:13:51.932079+00:00
-- url     : https://prove2.me/submissions/319013e4-b93a-484f-a47a-9574eb2414f5

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_99.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EssFiniteTypeIntStalk
import Definitions.hex_93.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndCharExistsOfIsMonHom
import Definitions.hex_88.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterGroupFinrankLeMinSignatureUnitaryTrait
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_34.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinimalPsiCoordinateAssociatedFourierPowerStatement
import Definitions.hex_18.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerActionSemiAbelianAlongTraitsOpenStatement
import Definitions.hex_9f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitCentredClosedPointStatement
import Definitions.hex_c7.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformiserOrderEqOfAssociatedStalkImageStatement
import Definitions.hex_70.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedPosDefFiniteProjectiveLatticeStatement
import Definitions.hex_3e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitLatticeMapAtClosedPointStatement
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompletedLocalRingEndomorphismCharacterActStatement
import Definitions.hex_12.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalHomCompletedStalkToDvrOverTraitStatement
import Definitions.hex_3c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBalancedLatticeDataClosedPoint
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_ArcPull_IsArcBase_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_60.hex_b2.Thm_GlobalTheory_GlobalModelGuards_not_isUnit
import Theorems.hex_eb.hex_be.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_IsIntegers_not_isUnit
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.UPoinc GlobalTheory.UPoinc.ClosedPt
namespace GlobalTheory.UPoinc.ClosedPt
theorem _root_.solution {R V' X : Type} [CommRing R] [CommRing V'] [IsDomain V'] [AddCommGroup X] (g' : R →+* V') {w : V'}
    (hw : Irreducible w) (be : LinearMap.BilinForm ℤ X) {a b : X} {r s : R}
    (ha : 0 ≤ be a a ∧ Associated (g' r ^ 2) (w ^ (be a a).toNat))
    (hb : 0 ≤ be b b ∧ Associated (g' s ^ 2) (w ^ (be b b).toNat)) (hrs : r ∣ s) : be a a ≤ be b b := by
  have h0 : g' r ^ 2 ∣ g' s ^ 2 := pow_dvd_pow_of_dvd (map_dvd g' hrs) 2
  have h1 : w ^ (be a a).toNat ∣ w ^ (be b b).toNat :=
    (ha.2.dvd_iff_dvd_left).1 ((hb.2.dvd_iff_dvd_right).1 h0)
  have h2 := (pow_dvd_pow_iff hw.ne_zero hw.not_isUnit).1 h1
  have := Int.toNat_of_nonneg ha.1
  have := Int.toNat_of_nonneg hb.1
  omega
end GlobalTheory.UPoinc.ClosedPt
