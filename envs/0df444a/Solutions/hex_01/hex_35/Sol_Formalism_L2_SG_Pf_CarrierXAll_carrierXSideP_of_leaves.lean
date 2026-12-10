-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierXAll.carrierXSideP_of_leaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:51:01.425427+00:00
-- url     : https://prove2.me/submissions/43b72773-2689-40e5-a7c6-fcfa37272ea0

import Mathlib
import Definitions.hex_0f.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXPins
import Definitions.hex_49.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPOfRepairedModel
import Definitions.hex_86.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ThmSOwn
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_ca.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_IsLowUnitHBaseVector
import Definitions.hex_8b.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWinRX
import Definitions.hex_8b.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpWin
import Definitions.hex_90.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_L2SGPhiOfNeZeroAndLtInfty
import Definitions.hex_1d.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocFactorAll
import Definitions.hex_13.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopLocPf
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_d8.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniq
import Definitions.hex_ef.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXPinsP
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_a6.hex_b5.Thm_Formalism_FourierDecayAlt_P_orbital_integral_converges
import Theorems.hex_77.hex_bc.Thm_Formalism_L2_SG_LoopsCut_scale_le
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_79.hex_5a.Thm_Formalism_L2_SG_Pf_CarrierT_capacity_from_hermitian_char
import Theorems.hex_b7.hex_38.Thm_Formalism_L2_SG_Pf_CarrierXAll_carrierDataBuilt_of_hyp
import Theorems.hex_98.hex_33.Thm_Formalism_L2_SG_Pf_CarrierXAll_energy_compact_test_bound
import Theorems.hex_db.hex_a2.Thm_Formalism_L2_SG_Pf_CarrierXAll_gapOK_mono
import Theorems.hex_67.hex_ba.Thm_Formalism_L2_SG_Pf_CarrierXAll_lenI_big
import Theorems.hex_1b.hex_e2.Thm_Formalism_L2_SG_Pf_CarrierXAll_polys
import Theorems.hex_94.hex_9c.Thm_Formalism_L2_SG_Pf_CarrierXAll_scale_le
import Theorems.hex_17.hex_ae.Thm_Formalism_L2_SG_Pf_SzHypOf_deOf_eq
import Theorems.hex_37.hex_a8.Thm_Formalism_L2_SG_Pf_WuDec_gapOK_of_big
import Theorems.hex_2e.hex_e2.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p1
import Theorems.hex_23.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p2
import Theorems.hex_04.hex_e6.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p3
import Theorems.hex_20.hex_00.Thm_Formalism_L2_SG_RootPatterns_place
import Theorems.hex_d8.hex_49.Thm_Formalism_L2_S_Pv_Mom_gapOK_mono
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_95.hex_b5.Thm_Formalism_MainNotions_BridgeLemma_last_shifted_parameter_eq
import Theorems.hex_d9.hex_0b.Thm_Formalism_MainNotions_BridgeLemma_szh_gap
import Theorems.hex_bc.hex_cd.Thm_Formalism_MainNotions_BridgeLemma_szh_k_le
import Theorems.hex_e7.hex_c2.Thm_Formalism_MainNotions_S_five_le_k
import Theorems.hex_64.hex_73.Thm_Formalism_MainNotions_five_le_k
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix InnerProductSpace
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierXAll
open Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.BaseOf Formalism.L2.SG.Pf.Built Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.CarrierT Formalism.L2.SG.RealObj
open Formalism.FourierDecayAlt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups
open Formalism.L2.SG.AdBridge Formalism.L2.SG.DataInst Formalism.L2.SG.SpectralTiesReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable [Fact Formalism.L2.SG.Pf.CarrierT.CoefCapAll]
namespace Formalism.L2.SG.Pf.CarrierXAll
theorem _root_.solution (Cb : ℝ) (hLift : LiftAt3 Cb) (hX : XLeavesP) : CarrierSideBoundPositive Cb := by
  intro C₆ Cc hC6
  refine ⟨max (max (max Cc Cd) Ce) 1, ?_⟩
  intro CA hCA h1CA C0 CG CDel cT Cb' a2 a3 a4 a5 a6 a7
  set Cq : ℝ := 8400 * (|Cc| + |Cd| + |C₆| + |Ce| + |fourierDecayLevelZeroConst|) + 48120 with hCq
  obtain ⟨k1, hk1⟩ := lenI_big CDel Cb' Cq a4 a6
  refine ⟨max k1 1801, fun Cg cb Cw cTf CT C0f hcb hcT => ⟨29, max (max 1000 (25000 + 21 * (|Cc| + |Cd| + |Ce|))) (1000 + |Formalism.FourierDecayAlt.P.orbital_integral_converges.choose|), ?_⟩⟩
  intro C' Cl hC' hCl D L T u u' e τ Cp Th' i0 i0' νq X0 sd C Th F0 what₂ vR Q hTies hne hk hH0 hPl hSz hi hPt hNu
  have hClp : 1000 + |Formalism.FourierDecayAlt.P.orbital_integral_converges.choose| ≤ Cl := le_trans (le_max_right _ _) hCl
  have hk18' : 1801 ≤ D.R.k := by
    have : 1801 ≤ (gOf D e).k := le_trans (le_max_right _ _) hk
    exact this
  obtain ⟨θ, Ch, a, b, ξ, ξ', cc, hleaf⟩ :=
    hX CA C0 CG CDel cT Cb' Cg cb Cw cTf CT C0f C' Cl D L T u u' e τ Cp Th' i0 i0' νq X0 sd C Th vR Q hne hcb hcT hTies hC' hClp hk18' hH0 hPl hSz
      hi hPt hNu
  have h5 := Formalism.MainNotions.BridgeLemma.last_shifted_parameter_eq hH0.2.1
  obtain ⟨hG, hw, hw', hl1, hl2, hne', -⟩ := hSz
  have hOk : ∀ w, ((gOf D e).place w).Ok := hG.hplace

  have hcard : 0 < Fintype.card (InfinitePlace D.host.E) := by
    have h1 : (gOf D e).m ≤ (gOf D e).f := hG.hmf
    have h2 : (gOf D e).f = Fintype.card (InfinitePlace D.host.E) := rfl
    have h3 : (gOf D e).m = 2 * (gOf D e).r + 2 := rfl
    omega
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hcard
  have hDel1 : (1 : ℝ) ≤ (D.s.Del : ℝ) := (hOk w).hDel
  have hDel0 : (D.s.Del : ℝ) ≠ 0 := by linarith
  have hde := Formalism.L2.SG.Pf.SzHypOf.deOf_eq D h5 hDel0 τ u
  have hde' := Formalism.L2.SG.Pf.SzHypOf.deOf_eq D h5 hDel0 τ u'

  have hkk : k1 ≤ (gOf D e).k := le_trans (le_max_left _ _) hk
  have hlenI := hk1 (gOf D e) L.sc.b hkk hG
  have hlenI' : Cq * ((D.R.k : ℝ) * ((D.R.rS : ℝ) + 1) ^ 3 + ((D.R.rS : ℝ) + 1) ^ 4) ≤ (D.s.Del : ℝ) / 2 - 5 / 2 := hlenI
  obtain ⟨p1, p2, p3⟩ := polys D.R.k D.R.rS
  have hQ0 : 0 ≤ (D.R.k : ℝ) * ((D.R.rS : ℝ) + 1) ^ 3 + ((D.R.rS : ℝ) + 1) ^ 4 := by positivity
  have hCqc : ∀ c : ℝ, |c| ≤ |Cc| + |Cd| + |C₆| + |Ce| + |fourierDecayLevelZeroConst| →
      8400 * |c| * ((D.R.k : ℝ) * ((D.R.rS : ℝ) + 1) ^ 3 + ((D.R.rS : ℝ) + 1) ^ 4) ≤ (D.s.Del : ℝ) / 2 - 5 / 2 := by
    intro c hc
    refine le_trans ?_ hlenI'
    apply mul_le_mul_of_nonneg_right _ hQ0
    rw [hCq]; linarith
  have ac := abs_nonneg Cc
  have ad := abs_nonneg Cd
  have a6' := abs_nonneg C₆
  have ae := abs_nonneg Ce
  have a6e := abs_nonneg fourierDecayLevelZeroConst
  have hLc := scale_le (by positivity) p1 (hCqc Cc (by linarith))
  have hLd := scale_le (by positivity) p1 (hCqc Cd (by linarith))
  have hC6' := scale_le (by positivity) p2 (hCqc C₆ (by linarith))
  have hLe := scale_le (by positivity) p1 (hCqc Ce (by linarith))
  have hC6e := scale_le (by positivity) p2 (hCqc fourierDecayLevelZeroConst (by linarith))
  have hlen : 6 * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 3 + 6 * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ≤ (D.s.Del : ℝ) / 2 - 5 / 2 := by
    refine le_trans p3 (le_trans ?_ hlenI')
    apply mul_le_mul_of_nonneg_right _ hQ0
    rw [hCq]; linarith

  have hCA' : Cc ≤ CA := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hCA
  have hCAd : Cd ≤ CA := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hCA
  have hCAe : Ce ≤ CA := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCA

  have hS0 := hH0.1
  have hCl1000 : (1000 : ℝ) ≤ Cl := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCl
  have hgap : ∀ j, Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamD D (e (plE D j))) (Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L) :=
    fun j => Formalism.MainNotions.BridgeLemma.szh_gap hS0 (e (plE D j))
  have hrS : 2 * D.R.rS + 2 = D.R.m := Ranks.rS_two D.R
  have hr : D.R.r = 2 * D.R.rS + D.R.k + 1 := by unfold Ranks.r; omega
  have hkL := Formalism.MainNotions.BridgeLemma.szh_k_le hS0 (by linarith) τ
  have hk5 : (5 : ℝ) ≤ (D.R.k : ℝ) := by exact_mod_cast Formalism.MainNotions.BridgeLemma.five_le_k D
  have hL : (1 / 2 : ℝ) ≤ L.sc.L := by
    by_contra hc
    push Not at hc
    have h1 : Real.exp (2 * L.sc.L) < Real.exp 1 := Real.exp_lt_exp.mpr (by linarith)
    have h2 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    linarith
  have hf : (2 : ℝ) ≤ (D.R.f : ℝ) := by
    have : 2 ≤ D.R.f := by
      unfold Ranks.f Ranks.n; have := And.intro (Nat.one_le_two_pow (n := D.R.e)) (show 0 < D.R.ord by positivity); omega
    exact_mod_cast this
  have hf5 : (32 : ℝ) ≤ (D.R.f : ℝ) ^ 5 := by
    have : (2 : ℝ) ^ 5 ≤ (D.R.f : ℝ) ^ 5 := pow_le_pow_left₀ (by norm_num) hf 5
    norm_num at this; linarith
  have hn1801 : 1801 ≤ 2 * D.R.rS + D.R.k + 1 := by
    have : 1801 ≤ (gOf D e).k := le_trans (le_max_right _ _) hk
    have e1 : (gOf D e).k = D.R.k := rfl
    omega
  have hn1 : (1 : ℝ) ≤ (D.R.r : ℝ) := by rw [hr]; exact_mod_cast (by omega : 1 ≤ 2 * D.R.rS + D.R.k + 1)
  have hn19 : 0 ≤ (D.R.r : ℝ) ^ 19 := by positivity

  have hh16 : 16 * Cl * (D.R.r : ℝ) ^ 19 ≤ Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L := by
    have e1 : Cl * (D.R.r : ℝ) ^ 19 * 32 ≤ Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left hf5 (by positivity)
    have e2 : Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * (1 / 2) ≤ Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    linarith
  have hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS (Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L) := by
    refine gapOK_mono (Formalism.L2.SG.Pf.WuDec.gapOK_of_big D.R.k D.R.rS (by have := Formalism.MainNotions.BridgeLemma.five_le_k D; omega) hn1801) ?_
    have : ((2 * D.R.rS + D.R.k + 1 : ℕ) : ℝ) = (D.R.r : ℝ) := by rw [hr]
    rw [this]
    have h1 : 1 * (D.R.r : ℝ) ^ 19 ≤ Cl * (D.R.r : ℝ) ^ 19 := mul_le_mul_of_nonneg_right (by linarith) hn19
    linarith
  have hAh : decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS ≤ Cl * (D.R.r : ℝ) ^ 19 * (D.R.f : ℝ) ^ 5 * L.sc.L / 2 := by
    unfold decayThreshold
    have habs : |(|Cc| + |Cd| + |Ce|)| = |Cc| + |Cd| + |Ce| := abs_of_nonneg (by positivity)
    rw [habs]
    have hn' : (2 * (D.R.rS : ℝ) + D.R.k + 1) = (D.R.r : ℝ) := by rw [hr]; push_cast; ring
    rw [hn']
    have hCl2 : 25000 + 21 * (|Cc| + |Cd| + |Ce|) ≤ Cl := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCl
    have h7 : (D.R.r : ℝ) ^ 7 ≤ (D.R.r : ℝ) ^ 19 := pow_le_pow_right₀ hn1 (by norm_num)
    have hn7 : 0 ≤ (D.R.r : ℝ) ^ 7 := by positivity
    have hn19' : 0 ≤ (D.R.r : ℝ) ^ 19 := by positivity
    have e1 : (25000 + 21 * (|Cc| + |Cd| + |Ce|)) * (D.R.r : ℝ) ^ 7 ≤ Cl * (D.R.r : ℝ) ^ 19 :=
      mul_le_mul hCl2 h7 hn7 (by linarith)
    have hc0 : 0 ≤ Cl * (D.R.r : ℝ) ^ 19 := mul_nonneg (by linarith) hn19'
    linarith
  exact carrierDataBuilt_of_hyp T.X Ch Cb hLift capacity_from_hermitian_char hH0.1 hCl1000
    (by have : 1801 ≤ (gOf D e).k := le_trans (le_max_right _ _) hk; exact this) Cc C₆ u u' e hPl CA (deOf D τ u) (deOf D τ u')
    (lOf D (deOf D τ u) (deOf D τ u')) i0 i0' 1 (T.Y.FN u) (T.Y.FN u') νq _ a b ξ ξ' cc hleaf h5 hde hde' hOk hw hw'
    hl1 hl2 hne' hlen hLc hLd hC6' hCA' hCAd hLe hC6e hCAe _ hgap hok hAh hi hPt one_pos hNu
    (fun Θ TP A₀ hBuilt => energy_compact_test_bound T Ch u u' e hPl (host_v D) CA (deOf D τ u) (deOf D τ u')
      (lOf D (deOf D τ u) (deOf D τ u')) a b ξ ξ' cc i0' Θ TP A₀ X0 sd C Th vR Q i0 i0' νq (hleaf.2.2 Θ TP A₀) hBuilt)
end Formalism.L2.SG.Pf.CarrierXAll
