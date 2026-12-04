-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.levelAssemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:38:57.234044+00:00
-- url     : https://prove2.me/submissions/fcc8db6a-c50f-4f93-9047-c1669d0c8bbe

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_50.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx1_p_c
import Theorems.hex_02.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx1_p_ci
import Theorems.hex_6f.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx2_p_c
import Theorems.hex_84.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx2_p_ci
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [hF : Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution : LevelAssemble := by
  intro hF hP hPb hPP hN hNs P D _
  have z1 : zA P D ∈ zfnsA P D := by simp [zfnsA]
  have z2 : ziA P D ∈ zfnsA P D := by simp [zfnsA]
  have z3 : zbA P D ∈ zfnsA P D := by simp [zfnsA]
  have z4 : zbiA P D ∈ zfnsA P D := by simp [zfnsA]
  have z5 : ggA P D ∈ zfnsA P D := by simp [zfnsA]
  have z6 : ggiA P D ∈ zfnsA P D := by simp [zfnsA]
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hF P D
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hN P D
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hNs P D
  refine ⟨{
    p := pA P D, pb := pbA P D, c := cA P D, ci := ciA P D, cb := cbA P D, cbi := cbiA P D, ζ := zA P D, ζi := ziA P D,
    ζb := zbA P D, ζbi := zbiA P D, GG := ggA P D, GGi := ggiA P D, nab := nabA P D, nabs := nabsA P D, TT := (P.TT : ℂ),
    fns_comm := f0,
    c_ci := fun l => (f1 l).1, ci_c := fun l => (f1 l).2.1, cb_cbi := fun l => (f1 l).2.2.1, cbi_cb := fun l => (f1 l).2.2.2,
    ζ_ζi := f2, ζi_ζ := f3, ζb_ζbi := f4, ζbi_ζb := f5, GG_GGi := f6, GGi_GG := f7, GG_def := f8,
    p_c := fun l m => (hP P D l).1 m, p_ci := fun l m => (hP P D l).2.1 m,
    p_cb := fun l m => (hP P D l).2.2 _ (Or.inl (Or.inl ⟨m, rfl⟩)),
    p_cbi := fun l m => (hP P D l).2.2 _ (Or.inl (Or.inr ⟨m, rfl⟩)),
    p_ζ := fun l => (hP P D l).2.2 _ (Or.inr z1), p_ζi := fun l => (hP P D l).2.2 _ (Or.inr z2),
    p_ζb := fun l => (hP P D l).2.2 _ (Or.inr z3), p_ζbi := fun l => (hP P D l).2.2 _ (Or.inr z4),
    p_GG := fun l => (hP P D l).2.2 _ (Or.inr z5), p_GGi := fun l => (hP P D l).2.2 _ (Or.inr z6),
    pb_cb := fun l m => (hPb P D l).1 m, pb_cbi := fun l m => (hPb P D l).2.1 m,
    pb_c := fun l m => (hPb P D l).2.2 _ (Or.inl (Or.inl ⟨m, rfl⟩)),
    pb_ci := fun l m => (hPb P D l).2.2 _ (Or.inl (Or.inr ⟨m, rfl⟩)),
    pb_ζ := fun l => (hPb P D l).2.2 _ (Or.inr z1), pb_ζi := fun l => (hPb P D l).2.2 _ (Or.inr z2),
    pb_ζb := fun l => (hPb P D l).2.2 _ (Or.inr z3), pb_ζbi := fun l => (hPb P D l).2.2 _ (Or.inr z4),
    pb_GG := fun l => (hPb P D l).2.2 _ (Or.inr z5), pb_GGi := fun l => (hPb P D l).2.2 _ (Or.inr z6),
    p_p := fun l m => (hPP P D l m).1, p_pb := fun l m => (hPP P D l m).2.1, pb_pb := fun l m => (hPP P D l m).2.2.1,
    p_nab := fun l => (hPP P D l l).2.2.2.1, pb_nab := fun l => (hPP P D l l).2.2.2.2.1,
    p_nabs := fun l => (hPP P D l l).2.2.2.2.2.1, pb_nabs := fun l => (hPP P D l l).2.2.2.2.2.2,
    nab_ζ := n1, nab_ζi := n2, nab_ζb := n3, nab_ζbi := n4, nab_GG := n5, nab_GGi := n6,
    nab_c := fun l => n7 _ (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))), nab_ci := fun l => n7 _ (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))),
    nab_cb := fun l => n7 _ (Or.inl (Or.inr ⟨l, rfl⟩)), nab_cbi := fun l => n7 _ (Or.inr ⟨l, rfl⟩),
    nabs_ζb := s1, nabs_ζbi := s2, nabs_ζ := s3, nabs_ζi := s4, nabs_GG := s5, nabs_GGi := s6,
    nabs_c := fun l => s7 _ (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))), nabs_ci := fun l => s7 _ (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))),
    nabs_cb := fun l => s7 _ (Or.inl (Or.inr ⟨l, rfl⟩)), nabs_cbi := fun l => s7 _ (Or.inr ⟨l, rfl⟩) }, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
end Formalism.FourierDecayAlt.P.MAx1
