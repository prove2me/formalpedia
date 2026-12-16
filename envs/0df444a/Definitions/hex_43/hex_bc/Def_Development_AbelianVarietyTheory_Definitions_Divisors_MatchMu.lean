-- Prove2me | Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchMu
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_MatchMu
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:06:23.62933+00:00
-- url     : https://prove2.me/theorems/43bc0430-b082-554e-a622-0e5930c5f28a
-- title:
--   Match Mu
-- statement:
--   Definitions and structural lemmas for Match Mu, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/MatchMu.lean

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_MumFam_LinHom_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_58.hex_86.Thm_GlobalTheory_PolDeg_IsMumfordOf_unif
import Theorems.hex_b7.hex_e8.Thm_GlobalTheory_PolFan_IsCone_comp
import Theorems.hex_93.hex_6e.Thm_GlobalTheory_PolFan_IsFine_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid
open scoped TensorProduct Classical
namespace GlobalTheory.BCFL
variable {p : ℕ} [Fact p.Prime]
def muSet (G : HTGroup p) (r : ℕ) (w₀ : Fin G.m) : Set (Gr G r) :=
  {δ | GlobalTheory.LKLoc.KotInv p (Q0 p) 1 r δ.1 (-1) ∧
    (∀ w, (∀ i j, ((δ.2 w)⁻¹).val i j ∈ intKQ p (G.Fw w) r) ∧
      ‖Algebra.norm ℚ_[p] (δ.2 w).val.det‖ = (p : ℝ) ^ (r * if w = w₀ then 1 else 0)) ∧
    1 < ‖GlobalTheory.LKGeo.mulKQ (G.Fw w₀) r ((sigKQ p (G.Fw w₀) r)^[r - 1] (δ.2 w₀).val.det)‖}
def phiMu (G : HTGroup p) (r : ℕ) (w₀ : Fin G.m) (δ : Gr G r) : ℂ :=
  if δ ∈ muSet G r w₀ then 1 else 0
def MatchMu : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (r : ℕ), 0 < r → ∀ w₀ : Fin G.m,
    ∃ f' : Gr G 1 → ℂ, IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) (KHT p G.m G.n 1 G.Fw) f' ∧
      (∀ k₁ ∈ KHT p G.m G.n 1 G.Fw, ∀ k₂ ∈ KHT p G.m G.n 1 G.Fw, ∀ g, f' (k₁ * g * k₂) = f' g) ∧
      Match G r (KHT p G.m G.n r G.Fw) (phiMu G r w₀) (KHT p G.m G.n 1 G.Fw) f'
variable (p)
def inclW (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ) : GL (Fin n) K →* GL (Fin n) (KQ p K r) :=
  GeneralLinearGroup.map (inclK p K r).toRingHom
def centK (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ) (γ : GL (Fin n) K) : Subgroup (GL (Fin n) K) :=
  Subgroup.centralizer {γ} ⊓ (Kres p K n 1).comap (inclW p K n 1)
def LMatch (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r : ℕ) (φ : GL (Fin n) (KQ p K r) → ℂ)
    (f : GL (Fin n) (KQ p K 1) → ℂ) : Prop :=
  ∀ γ : GL (Fin n) K, (γ : Matrix (Fin n) (Fin n) K).charpoly.Separable →
    (∀ δ z : GL (Fin n) (KQ p K r), nrmRes p K n r δ = z⁻¹ * inclW p K n r γ * z →
      GlobalTheory.LKCount.orbC (sigRes p K n r) (Kres p K n r)
                   ((centK p K n γ).map ((MulAut.conj z⁻¹).toMonoidHom.comp (inclW p K n r))) δ φ =
        GlobalTheory.LKCount.orbC (sigRes p K n 1) (Kres p K n 1) ((centK p K n γ).map (inclW p K n 1))
          (inclW p K n 1 γ) f) ∧
    ((¬ ∃ δ z : GL (Fin n) (KQ p K r), nrmRes p K n r δ = z⁻¹ * inclW p K n r γ * z) →
      GlobalTheory.LKCount.orbC (sigRes p K n 1) (Kres p K n 1) ((centK p K n γ).map (inclW p K n 1))
        (inclW p K n 1 γ) f = 0)
def phiW (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r c : ℕ) (δ : GL (Fin n) (KQ p K r)) : ℂ :=
  if (∀ i j, (δ⁻¹).val i j ∈ intKQ p K r) ∧ ‖Algebra.norm ℚ_[p] δ.val.det‖ = (p : ℝ) ^ (r * c) ∧
      (c = 1 → 1 < ‖GlobalTheory.LKGeo.mulKQ K r ((sigKQ p K r)^[r - 1] δ.val.det)‖) then 1 else 0
def phiS (r : ℕ) (δ : GL (Fin 1) (Qr p r)) : ℂ := if GlobalTheory.LKLoc.KotInv p (Q0 p) 1 r δ (-1) then 1 else 0
def fS (r : ℕ) (g : GL (Fin 1) (Qr p 1)) : ℂ := if GlobalTheory.LKLoc.KotInv p (Q0 p) 1 1 g (-(r : ℤ)) then 1 else 0
def latO (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ) : AddSubgroup (Fin n → KQ p K 1) :=
  AddSubgroup.pi Set.univ fun _ => (intKQ p K 1).toAddSubgroup
def rhoD (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n : ℕ) (h : Matrix (Fin n) (Fin n) (KQ p K 1)) : ℕ :=
  Nat.log (ReciprocityTheory.DiscreteGroups.LocalClassField.qK p K)
    (((latO p K n).map (Matrix.mulVecLin h).toAddMonoidHom ⊔
      (latO p K n).map (DistribMulAction.toAddMonoidHom (Fin n → KQ p K 1)
        (inclK p K 1 ((GlobalTheory.LKLoc.unif p K : Kˣ) : K)))).relIndex (latO p K n))
def fW (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (n r c : ℕ) (g : GL (Fin n) (KQ p K 1)) : ℂ :=
  if c = 0 then (if g ∈ Kres p K n 1 then 1 else 0)
  else if (∀ i j, (g⁻¹).val i j ∈ intKQ p K 1) ∧ ‖Algebra.norm ℚ_[p] g.val.det‖ = (p : ℝ) ^ r then
    ∏ i ∈ Finset.Ico 1 (rhoD p K n (g⁻¹).val), (1 - (ReciprocityTheory.DiscreteGroups.LocalClassField.qK p K : ℂ) ^ i)
  else 0
end GlobalTheory.BCFL


