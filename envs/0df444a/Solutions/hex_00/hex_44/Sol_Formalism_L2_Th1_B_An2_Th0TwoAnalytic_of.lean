-- Prove2me | solution 1 for Formalism.L2.Th1.B.An2.Th0TwoAnalytic_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:11:53.487661+00:00
-- url     : https://prove2.me/submissions/235284c5-e903-45be-accc-ce1188338a00

import Definitions.hex_42.hex_3d.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_Th0FromPhPrime
import Definitions.hex_d9.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_GoodModelLattice
import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_b7.hex_4c.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalI
import Definitions.hex_74.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementJ
import Definitions.hex_1a.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Th0TwoAnalyticOf
import Theorems.hex_64.hex_6c.Thm_Formalism_L2_Th1_B_An2_norm_transport
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
import Theorems.hex_76.hex_99.Thm_Formalism_L2_Th1_A_bridgeCurve3
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_28.hex_bb.Thm_Formalism_L2_Th1_A_bridgeTwoMore
import Theorems.hex_06.hex_19.Thm_Formalism_L2_Th1_A_bridgeWp
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_31.hex_af.Thm_Formalism_L2_Th1_B_Crv2_logPair
import Theorems.hex_d1.hex_3a.Thm_Formalism_L2_Th1_B_Crv2_twoHyp
import Theorems.hex_aa.hex_02.Thm_Formalism_L2_Th1_B_Map_map_wOf
import Theorems.hex_86.hex_5a.Thm_Formalism_L2_Th1_B_th0Vanish
import Theorems.hex_59.hex_87.Thm_Formalism_L2_Th1_B_twoAdicScalars
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_d5.hex_7a.Thm_Formalism_L2_Th1_D_BrC_logPair
import Theorems.hex_db.hex_3d.Thm_Formalism_L2_Th1_E_AnaSysW_px_ptW
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_e1.hex_f7.Thm_Formalism_L2_Th1_E_Two_oneUnit_fExp_neg
import Theorems.hex_23.hex_f8.Thm_Formalism_L2_Th1_E_inWTh0
import Theorems.hex_a8.hex_80.Thm_Formalism_L2_Th1_E_weierstrass_series_eq_transported
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_8b.hex_3c.Thm_Formalism_L2_Th1_F_kerRepsCard
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist
import Theorems.hex_f3.hex_4c.Thm_Formalism_L2_Th1_F_pDerivZero
import Theorems.hex_69.hex_67.Thm_Formalism_L2_Th1_F_quasiPeriodConstIsogeny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.An2
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq)
open Formalism.G (unitBall)
open Formalism.L2.Th1.F (MulStable IsKerReps taylor0 pSeries)
open Formalism.L2.Th1.E (Unif ptW inW px py IntCurve OneUnit)
open Formalism.L2.Th1.A (fgl iSer logSer expSer wpReg g₂ g₃ IntModel xS)
namespace Formalism.L2.Th1.B.An2
theorem _root_.solution (hE : HalfFibreExists) (hF : FibreZInstance) (hH : HalfShiftSeries)
    (hM : FibreMap) : ThetaZeroTwoAnalytic := by
  intro L ι W hU hW α ω₀ b b' hα hmul hω hω2 hb hb' hnb hnb' hno hxT hxQ
  obtain ⟨Sq, hSq⟩ := hE L α ω₀ hα hmul hω hno
  obtain ⟨S, hS⟩ := Formalism.L2.Th1.F.kerRepsExist L α hα hmul
  obtain ⟨hcard, hfib⟩ := hF L α ω₀ S Sq hα hmul hS hω hω2 hSq
  rw [hH L ω₀ hω hω2] at hfib
  have hfib' := hM ℂ ℂ_[2] (ι : ℂ →+* ℂ_[2]) _ _ Sq _ _ _ _ _ hfib
  have hP := Formalism.L2.Th1.E.weierstrass_series_eq_transported 2 L ι W hU

  have hpx : px W (ptW 2 L ι W (ω₀ / 2)) = ι (L.weierstrassP (ω₀ / 2)) - W.b₂ / 12 :=
    Formalism.L2.Th1.E.AnaSysW.px_ptW hU _ hω2
  have he : px W (ptW 2 L ι W (ω₀ / 2)) + W.b₂ / 12 = ι (L.weierstrassP (ω₀ / 2)) := by
    rw [hpx]; ring
  have hEq : W.toAffine.Equation (px W (ptW 2 L ι W (ω₀ / 2)))
      (Formalism.L2.Th1.E.AnaSysW.yc 2 L ι W (ω₀ / 2)) := by
    rw [hpx]
    exact (Formalism.L2.Th1.E.AnaSysW.nonsing hU _ hω2).1
  have hd : L.derivWeierstrassP (ω₀ / 2) = 0 :=
    (Formalism.L2.Th1.F.pDerivZero L _ hω2).2 (by
      have : 2 * (ω₀ / 2) = ω₀ := by ring
      rw [this]; exact hω)
  have h2 : 2 * Formalism.L2.Th1.E.AnaSysW.yc 2 L ι W (ω₀ / 2) + W.a₁ * px W (ptW 2 L ι W (ω₀ / 2)) + W.a₃
      = 0 := by
    rw [hpx]
    unfold Formalism.L2.Th1.E.AnaSysW.yc
    rw [hd, map_zero]
    ring
  have hy : ‖Formalism.L2.Th1.E.AnaSysW.yc 2 L ι W (ω₀ / 2)‖ ≤ 1 :=
    ((Formalism.L2.Th1.A.bridgeTwoMore ℂ_[2] W _ _ hEq h2).2.2 hW hxT).1

  obtain ⟨hLaw, hi, -⟩ := Formalism.L2.Th1.A.bridgeLaw ℂ_[2] W hW
  have hlp := Crv2.logPair W
  obtain ⟨hEnd, hcl, h0, hne, h1, hb1, hb2⟩ :=
    twoAdicScalars ℂ_[2] (fgl W) (logSer W) (expSer W) b b' hLaw hlp hnb hnb'

  have hQn : ∀ Q : Sq, (Q : ℂ) ∉ L.lattice := by
    intro Q hQ
    apply (hSq.1 Q Q.2).2
    rw [two_mul]
    exact add_mem hQ hQ
  have hcQ : ∀ Q : Sq, px W (ptW 2 L ι W (Q : ℂ)) + W.b₂ / 12 = ι (L.weierstrassP (Q : ℂ)) := by
    intro Q
    rw [Formalism.L2.Th1.E.AnaSysW.px_ptW hU _ (hQn Q)]
    ring
  have hk : (ι : ℂ →+* ℂ_[2]) (3 * L.weierstrassP (ω₀ / 2) ^ 2 - L.g₂ / 4) =
      3 * ι (L.weierstrassP (ω₀ / 2)) ^ 2 - ι L.g₂ / 4 := by
    simp only [RingEquiv.coe_toRingHom, map_sub, map_mul, map_pow, map_div₀, map_ofNat]
  rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, Map.map_wOf, hk, ← hP] at hfib'
  have hZ : IsFibreZ (wpReg W)
      (PowerSeries.C (px W (ptW 2 L ι W (ω₀ / 2)) + W.b₂ / 12) +
        PowerSeries.C (3 * (px W (ptW 2 L ι W (ω₀ / 2)) + W.b₂ / 12) ^ 2 - g₂ W / 4) *
          wOf (px W (ptW 2 L ι W (ω₀ / 2)) + W.b₂ / 12) (wpReg W))
      (fun Q : Sq => px W (ptW 2 L ι W (Q : ℂ)) + W.b₂ / 12)
      (fun Q : Sq => PowerSeries.map (ι : ℂ →+* ℂ_[2]) (taylor0 fun z => L.weierstrassP (z + (Q : ℂ))))
      (fun Q : Sq => PowerSeries.map (ι : ℂ →+* ℂ_[2]) (taylor0 fun z => L.weierstrassP (z - (Q : ℂ))))
      (ι α)
      (ι (∑ P ∈ S, L.weierstrassP P)) := by
    rw [he, hU.1]
    simp only [hcQ]
    exact hfib'
  have hN : ι α * ι (conj α) = 2 * (Fintype.card Sq : ℂ_[2]) := by
    rw [norm_transport ι α S.card (Formalism.L2.Th1.F.kerRepsCard L α S hα hmul hS), Fintype.card_coe]
    exact_mod_cast hcard.symm
  have hS2 : ι α * (ι α - ι (conj α)) * ι (Formalism.L2.Th1.F.s2 L) = ι (∑ P ∈ S, L.weierstrassP P) := by
    rw [← Formalism.L2.Th1.F.quasiPeriodConstIsogeny L α S hα hmul hS, ← Complex.mul_conj, ← map_sub, ← map_mul,
      ← map_mul]
    congr 1
    ring
  have hal : algebraMap ℚ_[2] ℂ_[2] (b : ℚ_[2]) = ι α := hb.symm
  have halb : algebraMap ℚ_[2] ℂ_[2] (b' : ℚ_[2]) = ι (conj α) := hb'.symm
  simp only [hal, halb] at hEnd hcl h0 hne h1 hb1 hb2
  have hV := (th0Vanish ℂ_[2] (g₂ W) (g₃ W) (ι (Formalism.L2.Th1.F.s2 L)) (W.b₂ / 12) W.a₁ W.a₃
    (px W (ptW 2 L ι W (ω₀ / 2))) (Formalism.L2.Th1.E.AnaSysW.yc 2 L ι W (ω₀ / 2)) (ι α) (ι (conj α))
    (ι (∑ P ∈ S, L.weierstrassP P)) (wpReg W) (logSer W) (expSer W) (iSer W) (xS W) (fgl W) Sq
    (fun Q : Sq => px W (ptW 2 L ι W (Q : ℂ))) _ _ (Formalism.L2.Th1.A.bridgeWp ℂ_[2] W) hLaw hi hlp
    (Formalism.L2.Th1.A.bridgeCurve ℂ_[2] W hW) (Formalism.L2.Th1.A.bridgeCurve3 ℂ_[2] W hW)
    (Crv2.twoHyp W _ _ hW hEq h2 hxT hy) (fun Q => hxQ _ (hSq.1 Q Q.2).1) hZ hN hS2 hEnd hcl h0 hne
    h1 hb1 hb2).1
  have hV' : Simeq (ι := Unit)
      (evenSigmaLogAtTwoTorsion W (ι (Formalism.L2.Th1.F.s2 L)) (px W (ptW 2 L ι W (ω₀ / 2)))) 0 := hV
  refine ⟨hV', ?_⟩
  rw [Formalism.L2.Th1.E.inWTh0 2 L ι W hU ω₀ hω hω2]
  exact Formalism.L2.Th1.E.Two.oneUnit_fExp_neg hV'
end Formalism.L2.Th1.B.An2
