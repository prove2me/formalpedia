-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.aFromB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:41.181628+00:00
-- url     : https://prove2.me/submissions/1472c479-c58a-4cf3-a1d1-debadf679ec6

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_f7.hex_a2.Thm_Formalism_FourierDecayAlt_TL_eff_Dr
import Theorems.hex_c7.hex_7b.Thm_Formalism_FourierDecayAlt_TL_eff_Drb
import Theorems.hex_1b.hex_bf.Thm_Formalism_FourierDecayAlt_TL_eff_Z
import Theorems.hex_ea.hex_86.Thm_Formalism_FourierDecayAlt_TL_eff_Zb
import Theorems.hex_df.hex_6c.Thm_Formalism_FourierDecayAlt_TL_qq_Dr
import Theorems.hex_03.hex_d2.Thm_Formalism_FourierDecayAlt_TL_cj_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_7e.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dr_Dri
import Theorems.hex_27.hex_c6.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drb_Drbi
import Theorems.hex_b3.hex_0c.Thm_Formalism_FourierDecayAlt_P_RuleGD_Drbi_Drb
import Theorems.hex_6d.hex_3d.Thm_Formalism_FourierDecayAlt_P_RuleGD_Dri_Dr
import Theorems.hex_7b.hex_a8.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_apply
import Theorems.hex_ac.hex_9a.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_fix
import Theorems.hex_26.hex_69.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Dr
import Theorems.hex_72.hex_ad.Thm_Formalism_FourierDecayAlt_P_RuleGD_comm_Drb
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_84.hex_79.Thm_Formalism_FourierDecayAlt_P_RuleGD_fns_Dr
import Theorems.hex_7f.hex_5a.Thm_Formalism_FourierDecayAlt_P_RuleGD_fns_Drb
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_07.hex_08.Thm_Formalism_FourierDecayAlt_TL_zetaQQ
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m___020c678e767a
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66
import Theorems.hex_a4.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__bi_812628c5ee53
import Theorems.hex_bd.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__i_0b1ea39e3534


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution : AFromB := by
  intro A _ _ _ _ r L st h Y hY hi
  obtain ⟨⟨a10, b10, a01, b01, a11, b11⟩, -⟩ := zetaQQ A r L st h.starLev h.start Y hY hi
  have e1 := eff_Dr L
  have e2 := eff_Drb L
  have e3 := eff_Z L
  have e4 := eff_Zb L
  have xc : ∀ g, Commute (st.x Y) g → Commute (st.xi Y) g := fun g hg => by
    obtain ⟨u, v⟩ := h.start.x_xi Y hi
    calc st.xi Y * g = st.xi Y * g * (st.x Y * st.xi Y) := by rw [u, mul_one]
      _ = st.xi Y * (st.x Y * g) * st.xi Y := by rw [hg.eq]; simp only [mul_assoc]
      _ = g * st.xi Y := by rw [← mul_assoc, v, one_mul]
  have xz : ∀ g ∈ zfns L, Commute (st.xi Y) g := fun g hg => xc g (h.start.x_fn Y g hg)
  have xe : st.x Y = L.GGi * st.QQ Y 1 1 := by rw [h.start.tau, ← mul_assoc, L.GGi_GG, one_mul]
  have xD : Commute (st.xi Y) L.Dr ∧ Commute (st.xi Y) L.Drb := by
    constructor <;> apply xc <;> rw [xe]
    · exact Commute.mul_left (fns_Dr L (m_GGi L)) (comm_Dr L fun l => (h.qq_site Y 1 1 _ (by simp [siteOps])).eq)
    · exact Commute.mul_left (fns_Drb L (m_GGi L)) (comm_Drb L fun l => (h.qq_site Y 1 1 _ (by simp [siteOps])).eq)
  have DD : L.Dr * L.Drb = L.Drb * L.Dr := comm_Drb L fun l => (fns_Dr L (m_cb L l)).symm
  have inv : ∀ {a ai g : A}, a * ai = 1 → ai * a = 1 → g * a = a * g → g * ai = ai * g := fun {a ai g} u v hg => by
    calc g * ai = ai * a * g * ai := by rw [v, one_mul]
      _ = ai * (g * a) * ai := by rw [hg]; simp only [mul_assoc]
      _ = ai * g := by rw [mul_assoc, mul_assoc, u, mul_one]
  have xt : ∀ f g, f ∈ zfns L → g ∈ zfns L → st.xi Y * (f * (g * st.QQ Y 1 1)) = f * g * L.GG := fun f g hf hg => by
    rw [h.start.tau, ← mul_assoc, (xz f hf).eq, mul_assoc, ← mul_assoc (st.xi Y), (xz g hg).eq, mul_assoc,
      ← mul_assoc (st.xi Y), (xz _ (by simp [zfns])).eq, mul_assoc L.GG, (h.start.x_xi Y hi).2, mul_one, mul_assoc]
  constructor
  · have q10 : cZ L (st.QQ Y 1 0) = st.QQ Y 1 0 + L.ζi * -st.QQ Y 1 1 := cj_add _ _ _ _ (by rw [a10, sub_eq_add_neg])
    have q11 : cZ L (st.QQ Y 1 1) = st.QQ Y 1 1 := cj_fix _ _ _ _ a11.eq
    have k1 : bP L st Y * L.Dr = L.Dr * cDr L (bP L st Y) := by
      rw [cDr, cj_apply, ← mul_assoc, ← mul_assoc, Dr_Dri, one_mul]
    have k2 : L.Dr * L.Di * bP L st Y * L.D = L.Dr * cZ L (cDr L (bP L st Y)) := by
      simp only [cZ, cDr, cj_apply, LevelData.Di, LevelData.D, mul_assoc]
    have k3 : cDr L (bP L st Y) - cZ L (cDr L (bP L st Y)) = L.ζbi * (L.ζi * st.QQ Y 1 1) * L.Ar (Y + 1) := by
      simp only [bP, nP, map_add, map_mul, (qq_Dr h Y _ _).1, (e1.P _).1, (e1.P _).2, (e3.P _).1, (e3.P _).2, add_zero,
        q10, q11, e1.f _ (m_ζbi L), e3.f _ (m_ζbi L)]
      noncomm_ring
    rw [k1, k2, ← mul_sub, k3, mul_assoc (L.Db * gI L), ← mul_assoc (st.xi Y), xD.1.eq, mul_assoc L.Dr,
      ← mul_assoc (st.xi Y), xt _ _ (by simp [zfns]) (by simp [zfns])]
    have s : L.Db * gI L * L.Dr = L.ζb * L.GGi := by
      have t1 : L.Drb * L.ζb * (L.Dri * L.Drbi * L.GGi) * L.Dr = L.ζb * (L.Drb * L.Drbi) * L.GGi * (L.Dri * L.Dr) := by
        have u1 : L.Dri * L.Drbi = L.Drbi * L.Dri :=
          inv (Drb_Drbi L) (Drbi_Drb L) (inv (Dr_Dri L) (Dri_Dr L) DD.symm).symm
        have u2 : L.GGi * L.Dri = L.Dri * L.GGi := inv (Dr_Dri L) (Dri_Dr L) (fns_Dr L (m_GGi L))
        rw [← fns_Drb L (m_ζb L), u1, mul_assoc L.Drbi L.Dri, ← u2]
        simp only [mul_assoc]
      rw [LevelData.Db, gI, t1, Drb_Drbi, Dri_Dr, mul_one, mul_one]
    rw [← mul_assoc, s, aP, ← mul_assoc]
    congr 1
    rw [mul_assoc L.ζb, ← mul_assoc L.GGi, ← mul_assoc L.GGi, fc L (m_GGi L) (m_ζbi L), mul_assoc L.ζbi,
      fc L (m_GGi L) (m_ζi L), ← mul_assoc L.ζbi, mul_assoc (L.ζbi * L.ζi), L.GGi_GG, mul_one, ← mul_assoc, L.ζb_ζbi, one_mul]
  · have q01 : cZb L (st.QQ Y 0 1) = st.QQ Y 0 1 + L.ζbi * st.QQ Y 1 1 := cj_add _ _ _ _ a01
    have q11 : cZb L (st.QQ Y 1 1) = st.QQ Y 1 1 := cj_fix _ _ _ _ b11.eq
    have k1 : bM L st Y * L.Drb = L.Drb * cDrb L (bM L st Y) := by
      rw [cDrb, cj_apply, ← mul_assoc, ← mul_assoc, Drb_Drbi, one_mul]
    have k2 : L.Drb * L.Dbi * bM L st Y * L.Db = L.Drb * cZb L (cDrb L (bM L st Y)) := by
      simp only [cZb, cDrb, cj_apply, LevelData.Dbi, LevelData.Db, mul_assoc]
    have k3 : cDrb L (bM L st Y) - cZb L (cDrb L (bM L st Y)) = -(L.ζi * (L.ζbi * st.QQ Y 1 1) * L.Avr (Y - 1)) := by
      simp only [bM, map_add, map_mul, (qq_Dr h Y _ _).2, (e2.M _).1, (e2.M _).2, (e4.M _).1, (e4.M _).2, sub_zero,
        q01, q11, e2.f _ (m_ζi L), e4.f _ (m_ζi L)]
      noncomm_ring
    rw [k1, k2, ← mul_sub, k3, mul_neg, mul_neg, neg_neg, mul_assoc (L.D * gI L), ← mul_assoc (st.xi Y), xD.2.eq,
      mul_assoc L.Drb, ← mul_assoc (st.xi Y), xt _ _ (by simp [zfns]) (by simp [zfns])]
    have s : L.D * gI L * L.Drb = L.ζ * L.GGi := by
      have t1 : L.Dr * L.ζ * (L.Dri * L.Drbi * L.GGi) * L.Drb = L.ζ * (L.Dr * L.Dri) * L.GGi * (L.Drbi * L.Drb) := by
        rw [← fns_Dr L (m_ζ L), mul_assoc L.Dri, ← inv (Drb_Drbi L) (Drbi_Drb L) (fns_Drb L (m_GGi L))]
        simp only [mul_assoc]
      rw [LevelData.D, gI, t1, Dr_Dri, Drbi_Drb, mul_one, mul_one]
    rw [← mul_assoc, s, aM, ← mul_assoc]
    congr 1
    rw [mul_assoc L.ζ, ← mul_assoc L.GGi, ← mul_assoc L.GGi, fc L (m_GGi L) (m_ζi L), mul_assoc L.ζi,
      fc L (m_GGi L) (m_ζbi L), ← mul_assoc L.ζi, mul_assoc (L.ζi * L.ζbi), L.GGi_GG, mul_one, ← mul_assoc, L.ζ_ζi, one_mul]
end Formalism.FourierDecayAlt.TL
