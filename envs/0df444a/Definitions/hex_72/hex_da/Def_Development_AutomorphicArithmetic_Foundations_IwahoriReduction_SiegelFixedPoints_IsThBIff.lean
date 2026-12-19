-- Prove2me | Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
-- name    : Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T16:53:05.026836+00:00
-- url     : https://prove2.me/theorems/72da8487-0850-594a-9266-7045be74e7a0
-- title:
--   Is Th BIff
-- statement:
--   Definitions and structural lemmas for Is Th BIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/IsThBIff.lean

import Mathlib
import Definitions.hex_96.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsZetaTW
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_f6.hex_3e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Gs
import Theorems.hex_25.hex_bf.Thm_Formalism_HermitianLattices_Ext_L3_HU_IsUnif0_ne_zero
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_10.hex_4d.Thm_Formalism_MainNotions_BridgeLemma_cmul
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_d1.hex_87.Thm_Formalism_MainNotions_G_Joints_F6_c1
import Theorems.hex_24.hex_9a.Thm_Formalism_MainNotions_LatticeVariant_Pack_eval
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_b7.hex_49.Thm_GlobalTheory_KeyRoot_IsValAt_ne_zero
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9a.hex_c9.Thm_GlobalTheory_NRows_Inputs_c1
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_88.hex_cf.Thm_GlobalTheory_TameQuot_IsUnifRoot_ne_zero
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_df.hex_87.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_cmul
import Theorems.hex_0e.hex_4a.Thm_PI_UnitaryGroupMassFormula_UJClassFin_den
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois
namespace UpperTheory.Kd.L
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}
def IsWit (X : Tower Ω ε) (N l n : ℕ) [Fact l.Prime] (b : X.Fn l) (f : X.Kˣ) : Prop :=
  Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) (f : X.K) ∧
    AdicCompletion.eval (idl l) (X.Kl l) n (b ![1, 0]) = X.cls l n f ∧
    ∀ δ ∈ CongruenceSubgroup.Gamma1 N, -δ ∈ CongruenceSubgroup.Gamma (l ^ n) →
      ∃ g : X.K, Inv X (CongruenceSubgroup.Gamma1 (N * l ^ n)) g ∧ (f : X.K) * X.sl (ofSL δ) f = g ^ (l ^ n)
instance topMu.neZero (l n m N : ℕ) [Fact l.Prime] [NeZero N] : NeZero (topMu l n m N) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne N))⟩
open Classical in

def Gs (N l M : ℕ) [NeZero M] : Finset SL(2, ZMod M) :=
  Finset.univ.filter fun γ => γ ∈ (Gam N l).map (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)))
def Tm (M b : ℕ) : SL(2, ZMod M) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) (ModularGroup.T ^ b)
def IsReps (N l M : ℕ) [NeZero M] (R : Finset SL(2, ZMod M)) : Prop :=
  R ⊆ Gs N l M ∧ ∀ γ ∈ Gs N l M, ∃! p : SL(2, ZMod M) × ℕ, p.1 ∈ R ∧ p.2 < M ∧ γ = p.1 * Tm M p.2
def ex (l n w : ℕ) (g : SL(2, ℤ)) : ℕ := ((en g 0 0 : ℤ) : ZMod (l ^ n)).val ^ w
def FF (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n m N : ℕ) [NeZero N] (x : ZMod N) (c d w : ℕ) (gm : (ZMod l)ˣ → SL(2, ℤ))
    (σ : Ω ≃ₐ[ℚ] Ω) : X.K :=
  ∏ r₀ : (ZMod l)ˣ, ∏ γ ∈ Gs N l (topMu l n m N),
    X.sl (ofSL (gm r₀ * liftSL _ γ)) (wkMu X l n m N x c d σ) ^ ex l n w (gm r₀ * liftSL _ γ)
def EE [CharZero Ω] (ε : Ω →+* ℂ) (l L N : ℕ) (x : ZMod N) (c d : ℕ) (g : SL(2, ℤ)) (r : ℚ) : Ω :=
  coefQ (l ^ L) (cmul
    (smF c 1 (N * l ^ L) (eOm ε (1 / ((N * l ^ L : ℕ) : ℚ))) (en g 0 0 * ((N : ℤ) + (x.val : ℤ) * (topT l L N : ℤ) * (l : ℤ) ^ L))
      ((N : ℤ) ^ 2 * en g 0 1))
    (smF d 1 (N * l ^ L) (eOm ε (1 / ((N * l ^ L : ℕ) : ℚ))) (en g 0 0 * (topT l L N : ℤ) * (l : ℤ) ^ L + en g 1 0)
      ((N : ℤ) * en g 1 1))) r
def redTop (l n m N : ℕ) (y : (ZMod (topM l n m (N * N)))ˣ) : (ZMod (l ^ (m + n)))ˣ :=
  Units.map (ZMod.castHom (Dvd.intro _ rfl : l ^ (m + n) ∣ topM l n m (N * N)) (ZMod (l ^ (m + n)))).toMonoidHom y
def bTop (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n m N : ℕ) (bB : (Ω ≃ₐ[ℚ] Ω) → X.Fn l) (s : Ω ≃ₐ[ℚ] Ω)
    (y : (ZMod (topM l n m (N * N)))ˣ) : X.Fn l :=
  X.galB l (repM (topM l n m (N * N)) y)
    (bB ((repM (topM l n m (N * N)) y)⁻¹ * s * repM (topM l n m (N * N)) (y * (cycM (topM l n m (N * N)) s)⁻¹)))
instance topM.neZero (l n m N : ℕ) [Fact l.Prime] [NeZero N] : NeZero (topM l n m (N * N)) :=
  ⟨Nat.mul_ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) (Nat.mul_ne_zero (NeZero.ne N) (NeZero.ne N))⟩
open Classical in

def bMid (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (n m N : ℕ) [NeZero N] (bB : (Ω ≃ₐ[ℚ] Ω) → X.Fn l) (s : Ω ≃ₐ[ℚ] Ω)
    (z : (ZMod (l ^ (m + n)))ˣ) : X.Fn l :=
  ∑ y ∈ Finset.univ.filter (fun y => redTop l n m N y = z), bTop X l n m N bB s y
open Classical in

def Fsum [CharZero Ω] (ε : Ω →+* ℂ) (l : ℕ) [Fact l.Prime] (n m N : ℕ) [NeZero N] (x : ZMod N) (c d w : ℕ)
    (gm : (ZMod l)ˣ → SL(2, ℤ)) (R : Finset SL(2, ZMod (topMu l n m N))) (z : (ZMod (l ^ (m + n)))ˣ) (r : ℚ) : Ω :=
  if r.den = 1 then
    (N : Ω) ^ 3 * ∑ y ∈ Finset.univ.filter (fun y => redTop l n m N y = z), ∑ r₀ : (ZMod l)ˣ, ∑ γ ∈ R,
      (ex l n w (gm r₀ * liftSL _ γ) : Ω) * repM (topM l n m (N * N)) y (EE ε l (m + n) N x c d (gm r₀ * liftSL _ γ) r)
  else 0
structure Par (l : ℕ) [Fact l.Prime] (N c d : ℕ) (gm : (ZMod l)ˣ → SL(2, ℤ)) : Prop where
  odd : l ≠ 2
  five : 5 ≤ N
  cop : ¬ l ∣ N
  c1 : 1 < c
  d1 : 1 < d
  cc : Nat.Coprime c (6 * l * N)
  dc : Nat.Coprime d (6 * l * N)
  g0 : ∀ r₀, gm r₀ ∈ CongruenceSubgroup.Gamma0 N
  ga : ∀ r₀, ((en (gm r₀) 0 0 : ℤ) : ZMod N) = ((en (gm 1) 0 0 : ℤ) : ZMod N)
  col : ∀ r₀ : (ZMod l)ˣ, (((gm r₀ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod l) =
    -(r₀ : ZMod l) * (((gm r₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod l)
end UpperTheory.Kd.L


