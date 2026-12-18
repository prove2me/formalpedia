-- Prove2me | solution 1 for GlobalTheory.USep.DescentBaseChange.tBase_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T02:47:11.5077+00:00
-- url     : https://prove2.me/submissions/b6eada50-af6d-4c9e-b84f-d4eec8533eb5

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_e8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaFamilyFromVeryDensePointsStatement
import Definitions.hex_73.hex_02.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSymplecticSystem
import Definitions.hex_e1.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaClosureOpenFamilyQprojFlatReducedExt
import Definitions.hex_f4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaSchemeSectionsGoodFibres
import Definitions.hex_78.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenericObjectMinimalPrimeModuliChart
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFibreThetaConstantsRatiosMemSubfieldStatement
import Definitions.hex_8a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianPartModelOverSubfield
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ab.hex_53.Thm_GlobalTheory_ArcPull_IsBC_injective
import Theorems.hex_e2.hex_62.Thm_GlobalTheory_CovTop_Inhab_exists_root
import Theorems.hex_f1.hex_5d.Thm_GlobalTheory_CubeFib_CubeSer_isUnit
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_IntDiv_exists_root
import Theorems.hex_71.hex_4c.Thm_GlobalTheory_IntegralJets_exists_root
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_82.hex_8b.Thm_GlobalTheory_SplitLevel_exists_root
import Theorems.hex_6d.hex_30.Thm_GlobalTheory_TameKummer_exists_root
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TorsCoord_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_83.hex_a9.Thm_GlobalTheory_USep_FrameRoot_exists_root
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.DescentBaseChange
namespace GlobalTheory.USep.DescentBaseChange
theorem _root_.solution (k₀ : Type) [Field k₀] [IsAlgClosed k₀] [CharZero k₀] (N : ℕ) (hN : N ≠ 0) : Nonempty (ZM.TBase k₀ N) := by
  haveI : NeZero (N : k₀) := ⟨Nat.cast_ne_zero.2 hN⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N k₀)
    (Polynomial.degree_cyclotomic_pos N k₀ (Nat.pos_of_ne_zero hN)).ne'
  have hp : IsPrimitiveRoot z N := (Polynomial.isRoot_cyclotomic_iff).1 hz
  exact ⟨⟨(hp.isUnit (Nat.pos_of_ne_zero hN).ne').unit, (Nat.cast_ne_zero.2 hN : (N : k₀) ≠ 0).isUnit,
    fun K _ β => hp.map_of_injective β.injective⟩⟩
end GlobalTheory.USep.DescentBaseChange
