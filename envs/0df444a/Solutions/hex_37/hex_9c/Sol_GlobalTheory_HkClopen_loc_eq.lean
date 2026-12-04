-- Prove2me | solution 1 for GlobalTheory.HkClopen.loc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:57:47.30513+00:00
-- url     : https://prove2.me/submissions/16f29361-59a5-40a7-a728-4c890af3dec5

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenWeilIsIff
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLevelCoverOfPowEqOne
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClopenLocusTorsionSectionsHeckeKernel
import Theorems.hex_46.hex_a6.Thm_GlobalTheory_HkClopen_range_subset_iff
import Theorems.hex_05.hex_af.Thm_GlobalTheory_LevelCover_exists_clopen_eq
import Theorems.hex_cf.hex_06.Thm_GlobalTheory_PairingLocus_exists_clopen_eq
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.HkClopen
variable {S : Scheme.{0}}
namespace GlobalTheory.HkClopen
theorem _root_.solution (G : Over S) [GrpObj G] (hG : IsAbelianScheme G) (n : ℕ) (hn : IsUnit (n : Γ(S, ⊤)))
    (a b : 𝟙_ (Over S) ⟶ G) (ha : a ^ n = 1) (hb : b ^ n = 1) :
    Loc fun _ _ _ x => toUnit (Over.mk x) ≫ a = toUnit (Over.mk x) ≫ b := by
  obtain ⟨U, hU, H⟩ := LevelCover.exists_clopen_eq G hG n hn a b ha hb
  exact ⟨(U : Set (𝟙_ (Over S)).left), ⟨hU, U.isOpen⟩, fun k _ _ x => (range_subset_iff x _).symm.trans (H _ (toUnit (Over.mk x))).symm⟩
end GlobalTheory.HkClopen
