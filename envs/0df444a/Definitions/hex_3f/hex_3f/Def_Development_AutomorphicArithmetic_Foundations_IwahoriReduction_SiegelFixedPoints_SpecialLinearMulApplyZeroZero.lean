-- Prove2me | Definitions.hex_3f.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_SpecialLinearMulApplyZeroZero
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_SpecialLinearMulApplyZeroZero
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T17:33:00.049707+00:00
-- url     : https://prove2.me/theorems/3f3f229f-b080-5eb0-a1a1-592f2288f387
-- title:
--   Special Linear Mul Apply Zero Zero
-- statement:
--   Definitions and structural lemmas for Special Linear Mul Apply Zero Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/SpecialLinearMulApplyZeroZero.lean

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_04.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialLinearGroupIntMapZmodSurjectiveStatement
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_TopStep_CongQ_red
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_1a.hex_c9.Thm_WlocSk_Grp_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L
namespace UpperTheory.Kd.L
abbrev rd (a : ℕ) : SL(2, ℤ) →* SL(2, ZMod a) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod a))
def red {a b : ℕ} (h : b ∣ a) : SL(2, ZMod a) →* SL(2, ZMod b) :=
  Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod b))
def cj {R : Type} [CommRing R] (u : Rˣ) (h : SL(2, R)) : SL(2, R) :=
  ⟨!![h 0 0, (u : R) * h 0 1; ((u⁻¹ : Rˣ) : R) * h 1 0, h 1 1], by
    have hd := h.det_coe
    rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two_of]
    have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    linear_combination hd - h 0 1 * h 1 0 * hu⟩
open Classical in
noncomputable def H2 (N : ℕ) [NeZero N] : Finset SL(2, ZMod (N * N)) :=
  Finset.univ.filter fun η => η ∈ (CongruenceSubgroup.Gamma1 N).map (rd (N * N))
end UpperTheory.Kd.L


