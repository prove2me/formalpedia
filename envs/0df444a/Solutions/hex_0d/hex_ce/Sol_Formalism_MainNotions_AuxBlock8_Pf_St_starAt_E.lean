-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.starAt_E
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:20:55.545539+00:00
-- url     : https://prove2.me/submissions/55bef1c7-3855-4bcc-97db-488b5dc87602

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_cf.hex_26.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_partner_count_of_central
import Theorems.hex_8f.hex_65.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_reps_fix
import Theorems.hex_f8.hex_ed.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_Nv_eq_card
import Theorems.hex_cd.hex_52.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_dMinus_spec
import Theorems.hex_9e.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_base
import Theorems.hex_e2.hex_44.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_a_bounds
import Theorems.hex_ed.hex_ab.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_gU_lower
import Theorems.hex_8e.hex_45.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_kinkHH
import Theorems.hex_1a.hex_d9.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_orbit_facts
import Theorems.hex_72.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_caseE_arith
import Theorems.hex_a6.hex_ca.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_lg_ge_one
import Theorems.hex_ac.hex_aa.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_lo_E
import Theorems.hex_92.hex_42.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_La_nonneg
import Theorems.hex_ec.hex_4d.Thm_Formalism_MainNotions_AuxBlock8_Pf_St_order_le_n
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_e4.hex_6b.Thm_UpperTheory_even_addOrderOf_hP_of_pow_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) {K : Consts} (hK : K.Nonneg) (P : ParameterChoice' D L) {C31 C bo : ℝ}
    (A1 : adm1 D L X C31) (hC31 : 0 < C31) (Nn : NumStar D L K C31 C bo) {a b : HH D → ℤ} (hW : InWin L a b)
    {p : ℕ} (hcand : Cand D L K p) (h0 : L.sc.p0 D.R.k ≤ (p : ℝ)) {t0 : HH D} (ht0 : t0 ∈ goodReps X p) {j : ℕ}
    (hj : j ∈ SizeData₂.lifts D) : StarAt X K C bo a b p j t0 := by
  classical
  obtain ⟨hN1, hnd, hnG⟩ := orbit_facts X A1 hC31 Nn hcand ht0
  obtain ⟨hp, hX, hc, hord, _⟩ := hcand
  obtain ⟨hLa, _, _, _, _, _, _, hDI, htI1, htI2, _, _, _, hPr1, _⟩ := hK
  obtain ⟨h500, hcw, hwb, hc0, _⟩ := base P
  have hfix : X.bs (stepP D p) t0 = t0 := reps_fix X (Finset.mem_filter.1 ht0).1
  have hord1 : 1 < addOrderOf (hP D p) := by
    have h1 : (1 : ℝ) < L.sc.x ^ (L.sc.eps / 4) :=
      Real.one_lt_rpow L.sc.one_lt_alt (by have := L.sc.eps_pos; positivity)
    exact_mod_cast lt_of_lt_of_le h1 hord
  have hlg := lg_ge_one P hp hX
  have hgl := gU_lower X K P hW hp hlg hj t0
  have hkk := kinkHH X P hW hp hc (UpperTheory.even_addOrderOf_hP_of_pow_le.2 D L p hord) hfix hj
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ha := sc_one_lt_a L.sc
  have hη := L.etaSz_pos
  have hδ := sc_delta1_pos L.sc
  have hlx := Nn.hlx
  have hNm0 : 0 ≤ Nm D := by unfold Nm; exact Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (addOrderOf (hP D p) : ℝ) := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ (D.R.k : ℝ) := Nat.cast_nonneg _
  have hlp : 0 ≤ Real.logb p L.sc.a := Real.logb_nonneg hp1 ha.le
  have hQ0 : 0 ≤ Qp L.sc p := by unfold Qp; positivity
  have hN0 : (0 : ℝ) ≤ (Nv X p t0 : ℝ) := by linarith
  have hw0 : 0 ≤ L.sc.w'' D.R.n := by linarith
  have hS2 : 0 ≤ L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k) :=
    add_nonneg (div_nonneg (by linarith) (by positivity))
      (div_nonneg (mul_nonneg (La_nonneg K hLa _) (by linarith)) (mul_nonneg hp0.le hk0))
  have hE0 : 0 ≤ K.DI * (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a :=
    mul_nonneg (mul_nonneg (mul_nonneg hDI (by positivity)) (by positivity)) hlp
  have hnle : addOrderOf (hP D p) ≤ D.R.n := order_le_n D _
  have hNle : Nv X p t0 ≤ D.R.n := by
    rw [Nv_eq_card X hc hfix]
    refine le_trans (Finset.card_le_univ _) ?_
    rw [Fintype.card_fin]
    exact hnle
  have hGw : K.Pr1 * (C31 * Real.log L.sc.x / L.sc.delta1) * L.sc.w'' D.R.n ≤
      C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 := by
    have h1 : 0 ≤ L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 :=
      div_nonneg (mul_nonneg hw0 (by linarith)) hδ.le
    have h2 := mul_le_mul_of_nonneg_right Nn.hCP h1
    calc K.Pr1 * (C31 * Real.log L.sc.x / L.sc.delta1) * L.sc.w'' D.R.n
        = K.Pr1 * C31 * (L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1) := by ring
      _ ≤ C * (L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1) := h2
      _ = C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 := by ring
  have hNp0 : 0 ≤ NplusF L.sc (addOrderOf (hP D p)) := by
    unfold NplusF
    exact mul_nonneg (mul_nonneg (by norm_num) hn0) hδ.le
  have hB0 : 0 ≤ Qp L.sc p * c6f K L p (addOrderOf (hP D p)) +
        (D.R.k : ℝ) * Qp L.sc p + (D.R.k : ℝ) * Real.logb p L.sc.a + cG L := by
    have e1 : (0 : ℝ) ≤ (DIf K L p (addOrderOf (hP D p)) : ℝ) := Nat.cast_nonneg _
    have e2 : 0 ≤ K.kappaThresholdTwo * NplusF L.sc (addOrderOf (hP D p)) * (D.R.k : ℝ) * Real.logb p L.sc.a :=
      mul_nonneg (mul_nonneg (mul_nonneg htI2 hNp0) hk0) hlp
    have e3 : 0 ≤ 4 * NplusF L.sc (addOrderOf (hP D p)) * cG L := mul_nonneg (mul_nonneg (by norm_num) hNp0) hc0
    have e4 : 0 ≤ 2 * (addOrderOf (hP D p) : ℝ) * cG L := mul_nonneg (mul_nonneg (by norm_num) hn0) hc0
    have e5 := mul_nonneg hk0 hQ0
    have e6 := mul_nonneg hk0 hlp
    have e7 : 0 ≤ Qp L.sc p * c6f K L p (addOrderOf (hP D p)) := mul_nonneg hQ0 (by unfold c6f; linarith)
    linarith
  have har := caseE_arith (Nv X p t0 : ℝ) (addOrderOf (hP D p) : ℝ) ((addOrderOf (hP D p) : ℝ) * L.sc.delta1)
    (Real.log L.sc.x) (C31 * Real.log L.sc.x / L.sc.delta1) (L.sc.w'' D.R.n) L.etaSz (cG L) (Nm D)
    (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k))
    (Qp L.sc p * c6f K L p (addOrderOf (hP D p)) +
        (D.R.k : ℝ) * Qp L.sc p + (D.R.k : ℝ) * Real.logb p L.sc.a + cG L)
    (K.DI * (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a)
    (K.kappaThresholdOne * (N1 L.sc : ℝ)) K.Pr1 K.kappaThresholdTwo C31 C bo (C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1)
    hN1 hnG hnd hw0 hη.le hc0 hNm0 hS2 hE0 hPr1 hGw Nn.hN1
    (Nn.hbo p hp h0 hX (addOrderOf (hP D p)) hnle)
  have hPr : Pr X K b p j t0 =
      (∑ s ∈ (topsOn X p t0).filter (fun s => ¬ IsV X p s), (fillG X b j (false, s) - (b s : ℝ))) +
      K.Pr1 * (addOrderOf (hP D p) : ℝ) * (L.sc.w'' D.R.n + L.etaSz + cG L + Nm D) := by
    unfold Pr
    rw [if_pos h0, partner_count_of_central hc]
  have htv : tv X K a b p t0 =
      tIf K L p (addOrderOf (hP D p)) (topsPos D p t0) (wPos D p t0 a) (wPos D p t0 b) := by
    unfold tv
    rw [if_neg (not_lt.2 h0)]
  have hDp : Dp K L p = DIf K L p (addOrderOf (hP D p)) := by
    unfold Dp
    rw [if_neg (not_lt.2 h0), partner_count_of_central hc]

  have hKk : 0 ≤ ∑ y ∈ (topsPos D p t0).filter (fun y => ¬ IsTypeV y),
        (if dMinus (topsPos D p t0) y = 0 then 0 else
          min (wPos D p t0 b y : ℝ) ((wPos D p t0 a (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y)) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y)) := by
    apply Finset.sum_nonneg
    intro y hy
    split_ifs with hd
    · exact le_rfl
    · have hyT : phi D p t0 y ∈ D.host.TT := (Finset.mem_filter.1 (Finset.mem_filter.1 hy).1).2
      have hxT : phi D p t0 (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y)) ∈ D.host.TT :=
        (Finset.mem_filter.1 (dMinus_spec _ y hd).2.2.1).2
      apply le_min
      · have := (hW _ hyT).2.2
        show (0 : ℝ) ≤ (b (phi D p t0 y) : ℝ)
        linarith
      · apply div_nonneg _ (by positivity)
        have := (a_bounds P hW hxT).1
        show (0 : ℝ) ≤ (a (phi D p t0 (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y))) : ℝ)
        linarith
  have hcardN : ((topsPos D p t0).card : ℝ) = (Nv X p t0 : ℝ) := by rw [Nv_eq_card X hc hfix]
  have htIf : tIf K L p (addOrderOf (hP D p)) (topsPos D p t0) (wPos D p t0 a) (wPos D p t0 b) =
      (∑ y ∈ (topsPos D p t0).filter (fun y => ¬ IsTypeV y),
        (if dMinus (topsPos D p t0) y = 0 then 0 else
          min (wPos D p t0 b y : ℝ) ((wPos D p t0 a (posAdd y (addOrderOf (hP D p) - dMinus (topsPos D p t0) y)) : ℝ) /
            (p : ℝ) ^ dMinus (topsPos D p t0) y))) +
      K.kappaThresholdOne * (Nv X p t0 : ℝ) * (N1 L.sc : ℝ) *
        (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k)) +
      K.kappaThresholdTwo * (Nv X p t0 : ℝ) * (Qp L.sc p * c6f K L p (addOrderOf (hP D p)) +
        (D.R.k : ℝ) * Qp L.sc p + (D.R.k : ℝ) * Real.logb p L.sc.a + cG L) +
      2 * (addOrderOf (hP D p) : ℝ) * cG L := by
    unfold tIf
    rw [hcardN]
  have ht0' : 0 ≤ tIf K L p (addOrderOf (hP D p)) (topsPos D p t0) (wPos D p t0 a) (wPos D p t0 b) := by
    rw [htIf]
    have e1 : 0 ≤ K.kappaThresholdOne * (Nv X p t0 : ℝ) * (N1 L.sc : ℝ) *
        (L.sc.a / (p : ℝ) ^ 2 + La K L.sc * L.sc.a / ((p : ℝ) * D.R.k)) :=
      mul_nonneg (mul_nonneg (mul_nonneg htI1 hN0) (Nat.cast_nonneg _)) hS2
    have e2 := mul_nonneg (mul_nonneg htI2 hN0) hB0
    have e3 : 0 ≤ 2 * (addOrderOf (hP D p) : ℝ) * cG L := mul_nonneg (mul_nonneg (by norm_num) hn0) hc0
    linarith
  have hceil := (Nat.ceil_lt_add_one ht0').le
  have hD := (Nat.ceil_lt_add_one (a := K.DI * NplusF L.sc (addOrderOf (hP D p)) * (L.sc.x ^ (Scale.A / 2)) ^ 2 *
      ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDI hNp0) (by positivity)) (by positivity)) hlp)).le
  unfold NplusF at hD
  have hDD : (DIf K L p (addOrderOf (hP D p)) : ℝ) ≤ K.DI * (40 * (addOrderOf (hP D p) : ℝ) * L.sc.delta1) *
      (L.sc.x ^ (Scale.A / 2)) ^ 2 * ((N1 L.sc : ℝ) ^ 5 + (D.R.k : ℝ) ^ 3) * Real.logb p L.sc.a + 1 := hD
  have hs : (Nv X p t0 : ℝ) * (3 * cG L * Real.logb p (2 * L.sc.a)) ≤
      (Nv X p t0 : ℝ) * (C * (cG L + L.etaSz) * Real.logb p (2 * L.sc.a)) := by
    apply mul_le_mul_of_nonneg_left _ hN0
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    have h1 := mul_le_mul_of_nonneg_right Nn.hC3 hc0
    have h2 : 0 ≤ C * L.etaSz := mul_nonneg (by linarith [Nn.hC3]) hη.le
    linarith
  unfold StarAt
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, lo_E K L C bo hc h0 hX, hPr, htv, hDp]
  have hcard : ((topsOn X p t0).card : ℝ) = (Nv X p t0 : ℝ) := rfl
  rw [hcard]
  linarith [hgl, hkk, har, hceil, hDD, hs, htIf]
end Formalism.MainNotions.AuxBlock8.Pf.St
