-- Prove2me | Definitions.hex_ba.hex_29.Def_Formalism_LocalToGlobal_Divisibility_LinkDef
-- name    : Formalism_LocalToGlobal_Divisibility_LinkDef
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:09:32.457363+00:00
-- url     : https://prove2.me/theorems/ba291d3a-ed8b-556e-912a-4464a5d42fce
-- title:
--   Link Def
-- statement:
--   Definitions and structural lemmas for Link Def, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/LinkDef.lean

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_8c.hex_c1.Thm_Formalism_DivisionValues_PlaceSumConjugation_lw_pos
import Theorems.hex_37.hex_04.Thm_Formalism_DivisionValues_W5_lw_nonneg
import Theorems.hex_93.hex_f8.Thm_Formalism_DivisionValues_place_log_sum_lw_nonneg
import Theorems.hex_2b.hex_5f.Thm_Formalism_DivisionValues_place_sum_natural
import Theorems.hex_2e.hex_73.Thm_Formalism_DivisionValues_reduction_lemma_second
import Theorems.hex_9f.hex_74.Thm_Formalism_DivisorInequality_places_ell_weighted_sum_le_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_2b.hex_58.Thm_Formalism_L2_Col_Sizes_a_pos
import Theorems.hex_19.hex_f2.Thm_Formalism_L2_DIV_BlockDat_HV_pos
import Theorems.hex_7b.hex_2f.Thm_Formalism_L2_DIV_BlockDat_HV_rat
import Theorems.hex_3a.hex_3a.Thm_Formalism_L2_DIV_BlockDat_Mt_lat
import Theorems.hex_53.hex_65.Thm_Formalism_L2_DIV_BlockDat_Pq_surj
import Theorems.hex_74.hex_0b.Thm_Formalism_L2_DIV_BlockDat_XQ_quot
import Theorems.hex_70.hex_0f.Thm_Formalism_L2_DIV_DefFam_GmOf_le
import Theorems.hex_98.hex_8e.Thm_Formalism_L2_DIV_DefFam_blockHyp_lift
import Theorems.hex_a2.hex_bd.Thm_Formalism_L2_DIV_DefFam_jw_le
import Theorems.hex_ae.hex_85.Thm_Formalism_L2_DIV_DefFam_side_WF
import Theorems.hex_38.hex_5a.Thm_Formalism_L2_DIV_FamIn_side_WF
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_2c.hex_b2.Thm_Formalism_L2_DIV_ebOf_spec
import Theorems.hex_2f.hex_a7.Thm_Formalism_L2_DIV_exponent_weight_spectral
import Theorems.hex_1d.hex_26.Thm_Formalism_L2_DIV_lift_lattices
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f7.hex_27.Thm_Formalism_L2_Indef_IndefRows_D_pos
import Theorems.hex_87.hex_80.Thm_Formalism_L2_Indef_IndefRows_dQ_eq
import Theorems.hex_48.hex_a0.Thm_Formalism_L2_Indef_IndefRows_rankZ
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
namespace Formalism.L2.DIV
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef
section Generic
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K}
open Classical in

def SyOf (Df : DefSide Bs) (S : IndefData Df) : Finset (HeightOneSpectrum (𝓞 K)) :=
  S.Tw ∪ (if h : (Function.support fun y => vw y (GmOf Df Bs.μ0 y)).Finite then h.toFinset else ∅)
theorem gm_support_finite [IsTotallyComplex K] {Df : DefSide Bs} (wf : Df.WF) (t : Bs.Tup) :
    (Function.support fun y => vw y (GmOf Df t y)).Finite := by
  have h := (reduction_lemma_second K Bs.K0 wf.cm Bs.v0 wf.conj (Df.nV t) (Df.dQ t) (Df.HV t) (wf.HV_rat t) (wf.HV_pos t)
    (Df.Pq t) (wf.Pq_surj t) (Df.XQ t) (wf.XQ_quot t) (Df.Mt t) (wf.Mt_lat t) (fun y => ebOf Df t y)
    (fun y => ebOf_spec wf t y)).1
  refine h.subset fun y hy => ?_
  rw [Function.mem_support] at hy ⊢
  exact mul_ne_zero (PlaceSumConjugation.lw_pos y).ne' (by exact_mod_cast hy)
theorem tw_sub_SyOf (Df : DefSide Bs) (S : IndefData Df) : S.Tw ⊆ SyOf Df S := by
  classical
  intro x hx
  unfold SyOf
  exact Finset.mem_union_left _ hx
theorem gram_det_unit_outside [IsTotallyComplex K] {Df : DefSide Bs} (wf : Df.WF) (S : IndefData Df) (hH0 : S.H0)
    (y : HeightOneSpectrum (𝓞 K)) (hy : y ∉ SyOf Df S) : vw y (Df.Gm (ebOf Df) (S.μ y) y) = 0 := by
  unfold SyOf at hy
  rw [dif_pos (gm_support_finite wf Bs.μ0)] at hy
  simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Function.mem_support, not_not] at hy
  have hμ : S.μ y = Bs.μ0 := by
    by_contra h
    exact hy.1 ((hH0.2 y).2 h)
  rw [hμ]
  exact hy.2
theorem vw_nat_le_of_dvd (w : HeightOneSpectrum (𝓞 K)) {a b : ℕ} (hb : 0 < b) (h : a ∣ b) :
    vw w (a : K) ≤ vw w (b : K) := by
  obtain ⟨c, rfl⟩ := h
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at hb
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hb
  have ha : (a : K) ≠ 0 := by exact_mod_cast ha0
  have hc : (c : K) ≠ 0 := by exact_mod_cast hc0
  have hcnn : 0 ≤ FractionalIdeal.count K w
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (c : K)) := by
    have e : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (c : K) =
        ((Ideal.span {(c : 𝓞 K)} : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
      rw [FractionalIdeal.coeIdeal_span_singleton, map_natCast]
    rw [e]
    exact FractionalIdeal.count_coe_nonneg K w _
  unfold vw
  rw [Nat.cast_mul, ← FractionalIdeal.spanSingleton_mul_spanSingleton,
    FractionalIdeal.count_mul K w (FractionalIdeal.spanSingleton_ne_zero_iff.mpr ha)
      (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc)]
  linarith
end Generic
section Concrete
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
def LiftExponentAtTwisted (A : FamIn K G Pl0 T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Zs : DefSub A.fam.amb)
    (μ : HeightOneSpectrum (𝓞 K) → T) (Tw : Finset (HeightOneSpectrum (𝓞 K)))
    (J0 : T → HeightOneSpectrum (𝓞 K) → Fin m → ℝ) : Prop :=
  ∀ y ∈ Tw, ∀ j : Fin m, ∃ Jn : ℕ, (Jn : ℝ) ≤ (ramw y : ℝ) * J0 (μ y) y j ∧
    ∀ a ∈ y.asIdeal ^ Jn, ∀ z ∈ (A.fam.L j (μ y)).cutZ (A.fam.lvlA P0 ψ0) (Zs.Zl j (μ y)),
      a • z ∈ Formalism.HermitianLatticesTheory.localization₂ y.asIdeal ((A.fam.L j (μ y)).delZ (A.fam.lvlA P0 ψ0) (Zs.Zl j (μ y)))
def etaYOf (A : FamIn K G Pl0 T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Zs : DefSub A.fam.amb) (s : ℕ)
    (μ : HeightOneSpectrum (𝓞 K) → T) (D : ℕ) (y : HeightOneSpectrum (𝓞 K)) (j : Fin m) : ℝ :=
  (A.fam.etaJW P0 ψ0 Zs j (μ y) y : ℝ) +
    (D : ℝ) * ((vw y (((A.fam.L j (μ y)).DG (A.fam.lvlA P0 ψ0) : ℕ) : K) : ℝ) + (vw y (s : K) : ℝ))
def lgDef {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl] (R : RecNums J Pl) (s : ℕ) : ℝ :=
  R.lam0 + Real.log (s : ℝ)
def etaSumBound {J : Type} (bd : J → ℝ) (dg s : ℕ) (j : J) : ℝ :=
  bd j + Real.log (dg : ℝ) + Real.log (s : ℝ)
theorem bi_def [IsTotallyComplex K] (A : FamIn K G Pl0 T m) {s : ℕ} (hOk : A.fam.Ok s) (P0 : Subgroup G)
    (ψ0 : P0 →* Kˣ) (Zs : DefSub A.fam.amb) (S : IndefRows (A.side P0 ψ0 Zs)) (y : HeightOneSpectrum (𝓞 K)) :
    (vw y ((A.side P0 ψ0 Zs).Gm (ebOf (A.side P0 ψ0 Zs)) (S.μ y) y) : ℝ) ≤
      (S.D : ℝ) * (vw y ((Fintype.card G * s : ℕ) : K) : ℝ) := by
  have h : vw y (GmOf (A.side P0 ψ0 Zs) (S.μ y) y) ≤
      (((A.side P0 ψ0 Zs).dQ (S.μ y) : ℕ) : ℤ) * vw y ((Fintype.card G * s : ℕ) : K) :=
    A.fam.GmOf_le hOk P0 ψ0 Zs (S.μ y) y
  rw [S.dQ_eq] at h
  exact_mod_cast h
theorem bLG_def {J Pl : Type} [Fintype J] [Fintype Pl] [DecidableEq Pl] (R : RecNums J Pl) {s : ℕ} (hs : 0 < s)
    (hG0 : Real.log (Fintype.card G) ≤ R.lam0) (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∑ y ∈ S, lw y * (vw y ((Fintype.card G * s : ℕ) : K) : ℝ) ≤ lgDef R s := by
  have hn : 0 < Fintype.card G * s := Nat.mul_pos Fintype.card_pos hs
  have h1 := (place_sum_natural K (Fintype.card G * s) hn).2.2 S
  have h2 : Real.log (((Fintype.card G * s : ℕ)) : ℝ) = Real.log (Fintype.card G : ℝ) + Real.log (s : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast Fintype.card_ne_zero) (by exact_mod_cast hs.ne')]
  unfold lgDef
  linarith
theorem biv_def (A : FamIn K G Pl0 T m) {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep) (P0 : Subgroup G)
    (ψ0 : P0 →* Kˣ) (Zs : DefSub A.fam.amb) (hst : Zs.Stable) (hin : Zs.InBlock) (S : IndefRows (A.side P0 ψ0 Zs))
    (J0 : T → HeightOneSpectrum (𝓞 K) → Fin m → ℝ) (h11 : LiftExponentAtTwisted A P0 ψ0 Zs S.μ S.Tw J0)
    (y : HeightOneSpectrum (𝓞 K)) (hy : y ∈ S.Tw) (j : Fin m) :
    (jw ((A.side P0 ψ0 Zs).HT j (S.μ y)) y ((A.side P0 ψ0 Zs).Tl j (S.μ y)) : ℝ) ≤
      ((ramw y : ℝ) * J0 (S.μ y) y j) * (S.D : ℝ) + etaYOf A P0 ψ0 Zs s S.μ S.D y j := by
  obtain ⟨Jn, hJn, hinc⟩ := h11 y hy j
  have wf := A.side_WF hOk P0 ψ0 Zs hst hin hsep
  have hD : (A.side P0 ψ0 Zs).dZ j (S.μ y) = S.D := S.rankZ wf j (S.μ y)
  have hlat := lift_lattices K G Pl0 (A.fam.L j (S.μ y)) (A.fam.lvlA P0 ψ0) (Zs.Zl j (S.μ y)) A.fam.v0 s
    (A.fam.blockHyp_lift hOk P0 ψ0 j (S.μ y))
  have hJ : A.fam.JJW P0 ψ0 Zs j (S.μ y) y ≤ Jn :=
    (exponent_weight_spectral K _ y ((A.fam.L j (S.μ y)).cutZ (A.fam.lvlA P0 ψ0) (Zs.Zl j (S.μ y)))
      ((A.fam.L j (S.μ y)).delZ (A.fam.lvlA P0 ψ0) (Zs.Zl j (S.μ y))) hlat.2.1 hlat.2.2.1).2 Jn hinc
  have h1 : jw ((A.side P0 ψ0 Zs).HT j (S.μ y)) y ((A.side P0 ψ0 Zs).Tl j (S.μ y)) ≤
      (A.fam.etaJW P0 ψ0 Zs j (S.μ y) y : ℤ) + ((A.side P0 ψ0 Zs).dZ j (S.μ y) : ℤ) *
        ((A.fam.JJW P0 ψ0 Zs j (S.μ y) y : ℤ) + vw y (((A.fam.L j (S.μ y)).DG (A.fam.lvlA P0 ψ0) : ℕ) : K) +
          vw y (s : K)) :=
    A.fam.jw_le hOk P0 ψ0 Zs j (S.μ y) y
  have h2 : (jw ((A.side P0 ψ0 Zs).HT j (S.μ y)) y ((A.side P0 ψ0 Zs).Tl j (S.μ y)) : ℝ) ≤
      (A.fam.etaJW P0 ψ0 Zs j (S.μ y) y : ℝ) + (((A.side P0 ψ0 Zs).dZ j (S.μ y) : ℕ) : ℝ) *
        ((A.fam.JJW P0 ψ0 Zs j (S.μ y) y : ℝ) + (vw y (((A.fam.L j (S.μ y)).DG (A.fam.lvlA P0 ψ0) : ℕ) : K) : ℝ) +
          (vw y (s : K) : ℝ)) := by
    exact_mod_cast h1
  have hDr : (((A.side P0 ψ0 Zs).dZ j (S.μ y) : ℕ) : ℝ) = (S.D : ℝ) := by exact_mod_cast hD
  rw [hDr] at h2
  have h3 : (A.fam.JJW P0 ψ0 Zs j (S.μ y) y : ℝ) ≤ (ramw y : ℝ) * J0 (S.μ y) y j :=
    le_trans (by exact_mod_cast hJ) hJn
  have hD0 : (0 : ℝ) ≤ S.D := Nat.cast_nonneg _
  have h4 := mul_le_mul_of_nonneg_left h3 hD0
  unfold etaYOf
  nlinarith
theorem twisted_place_eta_sum_le (A : FamIn K G Pl0 T m) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (Zs : DefSub A.fam.amb) {s : ℕ}
    (hs : 0 < s) (S : IndefRows (A.side P0 ψ0 Zs)) (bd : Fin m → ℝ) (hN : InEta A.fam P0 ψ0 Zs S.μ S.Tw bd)
    (dg : ℕ) (hdg : 0 < dg) (hdvd : ∀ j t, (A.fam.L j t).DG (A.fam.lvlA P0 ψ0) ∣ dg) (j : Fin m) :
    ∑ y ∈ S.Tw, lw y * etaYOf A P0 ψ0 Zs s S.μ S.D y j / (S.D : ℝ) ≤ etaSumBound bd dg s j := by
  have hDpos : (0 : ℝ) < S.D := by exact_mod_cast S.D_pos
  have e : (A.fam.R A.fam.μ0).dZ (A.fam.lvl P0 ψ0) (Zs.Z A.fam.μ0) = S.D := S.dQ_eq A.fam.base.μ0
  have hN' : ∑ y ∈ S.Tw, lw y * (A.fam.etaJW P0 ψ0 Zs j (S.μ y) y : ℝ) ≤ bd j * (S.D : ℝ) := by
    have h := hN j
    rw [e] at h
    exact h
  have hsplit : ∑ y ∈ S.Tw, lw y * etaYOf A P0 ψ0 Zs s S.μ S.D y j / (S.D : ℝ) =
      (∑ y ∈ S.Tw, lw y * (A.fam.etaJW P0 ψ0 Zs j (S.μ y) y : ℝ)) / (S.D : ℝ) +
        ((∑ y ∈ S.Tw, lw y * (vw y (((A.fam.L j (S.μ y)).DG (A.fam.lvlA P0 ψ0) : ℕ) : K) : ℝ)) +
          (∑ y ∈ S.Tw, lw y * (vw y (s : K) : ℝ))) := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold etaYOf
    field_simp
  have hA : (∑ y ∈ S.Tw, lw y * (A.fam.etaJW P0 ψ0 Zs j (S.μ y) y : ℝ)) / (S.D : ℝ) ≤ bd j := by
    rw [div_le_iff₀ hDpos]
    exact hN'
  have hB : ∑ y ∈ S.Tw, lw y * (vw y (((A.fam.L j (S.μ y)).DG (A.fam.lvlA P0 ψ0) : ℕ) : K) : ℝ) ≤
      Real.log (dg : ℝ) := by
    refine le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (W5.lw_nonneg y))
      ((place_sum_natural K dg hdg).2.2 S.Tw)
    exact_mod_cast vw_nat_le_of_dvd y hdg (hdvd j (S.μ y))
  have hC := (place_sum_natural K s hs).2.2 S.Tw
  rw [hsplit]
  unfold etaSumBound
  linarith
end Concrete
section Inputs
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
structure DivInputsDef (A : FamIn K G Pl0 T m) (s : ℕ) (P0 : Subgroup G) (ψ0 : P0 →* Kˣ) (P1 : Subgroup G)
    (ψ1 : P1 →* Kˣ) (Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs))
    (Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)) (Zsc : DefSub A.fam.amb → IndefScale A.fam.base) (C CH : ℝ)
    (Pk : IndefPkg A.fam.amb (faceOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) C CH)
    {Pl : Type} [Fintype Pl] [DecidableEq Pl] (R : RecNums A.fam.base.J Pl) (u : (Dc Pk.Zs).Mem)
    (Nu : Submodule (𝓞 K) (Fin ((Dc Pk.Zs).a u) → K)) (sg : HeightOneSpectrum (𝓞 K) → ℝ) where

  Nu_lat : Submodule.IsLattice K Nu

  sg_fin : (Function.support (shiftZ sg)).Finite

  Xc_unit : ∀ v, IsUnit ((Dc Pk.Zs).Xc u v).det

  a_pos : 0 < (Dc Pk.Zs).a u

  X0 : InfinitePlace K → Matrix (Fin ((A.side P1 ψ1 Pk.Zs).nV A.fam.base.μ0))
    (Fin ((A.side P1 ψ1 Pk.Zs).nV A.fam.base.μ0)) ℂ

  base_matrix_det_unit : ∀ v, IsUnit (X0 v).det ∧
    ((X0 v)⁻¹).conjTranspose * (X0 v)⁻¹ = ((A.side P1 ψ1 Pk.Zs).HV A.fam.base.μ0).map v.embedding

  ch : ColChain (Dc Pk.Zs) u

  hn : HtNums R (InfinitePlace K)

  nP : ∀ v, Formalism.HN.opNormAt (Pi.basisFun K (Fin (ch.c (Fin.last ch.mm)))) (ch.X (Fin.last ch.mm))
    (Pi.basisFun K (Fin ((A.side P1 ψ1 Pk.Zs).nV A.fam.base.μ0))).dualBasis (Formalism.HN.dualFrame X0) v ch.PtL ^ 2 ≤
      Real.exp hn.hPn

  cb : CBData ch.X ch.Kj

  nKcb : ∀ j v, Real.log (cb.sq j v) ≤ ∑ l ∈ Finset.univ.filter (fun l => ch.lf l = j), hn.sz l v

  eig6 : ∑ j, R.hX j ≤ ∑ j, ((Zsc Pk.Zs).num C CH).l6 j

  bd : A.fam.base.J → ℝ

  hN : InEta A.fam P0 ψ0 Pk.Zs Pk.core.base.μ Pk.core.base.Tw bd

  h11 : LiftExponentAtTwisted A P0 ψ0 Pk.Zs Pk.core.base.μ Pk.core.base.Tw (Zsc Pk.Zs).J0

  dg : ℕ

  dg_pos : 0 < dg

  dg_dvd : ∀ j t, (A.fam.L j t).DG (A.fam.lvlA P0 ψ0) ∣ dg

  hG0 : Real.log (Fintype.card G) ≤ R.lam0

  El3 : ℝ

  L3main : ∑ j, ((Zsc Pk.Zs).num C CH).l3 j ≤ (∑ j, ∑ ρ, R.pq j * R.w j ρ * R.logOm) + El3

  errB : El3 + lgDef R s + (∑ j, (((Zsc Pk.Zs).num C CH).E1 j + etaSumBound bd dg s j)) + 1 ≤ R.errB

  Q : ℝ

  de0 : 0 ≤ ((Zsc Pk.Zs).num C CH).de

  deQ : 3 * ((Zsc Pk.Zs).num C CH).de * Q ≤ 1

  Q1 : 1 ≤ Q

  Qb : boundB Pk.core (lgDef R s) 1 (etaSumBound bd dg s) + ((Zsc Pk.Zs).num C CH).hh + 28 * ((Zsc Pk.Zs).num C CH).la ≤ Q

  la_le : ((Zsc Pk.Zs).num C CH).la ≤ R.lam0

  constant_ge_twenty_eight : 28 ≤ R.C0
variable [IsTotallyComplex K] {A : FamIn K G Pl0 T m} {s : ℕ} {P0 : Subgroup G} {ψ0 : P0 →* Kˣ} {P1 : Subgroup G}
  {ψ1 : P1 →* Kˣ} {Dc : ∀ Zs : DefSub A.fam.amb, DefCols (A.side P1 ψ1 Zs)} {Sp : ∀ Zs : DefSub A.fam.amb, SPer (Dc Zs)}
  {Zsc : DefSub A.fam.amb → IndefScale A.fam.base} {C CH : ℝ} {Pk : IndefPkg A.fam.amb (faceOf A P0 ψ0 P1 ψ1 Dc Sp Zsc) C CH}
  {Pl : Type} [Fintype Pl] [DecidableEq Pl] {R : RecNums A.fam.base.J Pl} {u : (Dc Pk.Zs).Mem}
  {Nu : Submodule (𝓞 K) (Fin ((Dc Pk.Zs).a u) → K)} {sg : HeightOneSpectrum (𝓞 K) → ℝ}
def DivInputsDef.toDivInputs0 (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep)
    (I : DivInputsDef A s P0 ψ0 P1 ψ1 Dc Sp Zsc C CH Pk R u Nu sg) : DivInputs0 Pk.core R u Nu sg where
  Nu_lat := I.Nu_lat
  sg_fin := I.sg_fin
  Xc_unit := I.Xc_unit
  a_pos := I.a_pos
  X0 := I.X0
  base_matrix_det_unit := I.base_matrix_det_unit
  ch := I.ch
  hn := I.hn
  nP := I.nP
  cb := I.cb
  nKcb := I.nKcb
  eig6 := I.eig6
  eb := ebOf (A.side P0 ψ0 Pk.Zs)
  heb := ebOf_spec (A.side_WF hOk P0 ψ0 Pk.Zs Pk.stable Pk.inBlock hsep)
  Sy := SyOf (A.side P0 ψ0 Pk.Zs) Pk.core.base.toIndefData
  Sy_tw := tw_sub_SyOf _ _
  G0 := gram_det_unit_outside (A.side_WF hOk P0 ψ0 Pk.Zs Pk.stable Pk.inBlock hsep) Pk.core.base.toIndefData Pk.core.base.h0
  LG := lgDef R s
  E3 := 1
  E2 := etaSumBound I.bd I.dg s
  gy := fun y => (vw y ((Fintype.card G * s : ℕ) : K) : ℝ)
  ηy := etaYOf A P0 ψ0 Pk.Zs s Pk.core.base.μ Pk.core.base.D
  bi := fun y _ => bi_def A hOk P0 ψ0 Pk.Zs Pk.core.base.toIndefRows y
  bLG := bLG_def R (hOk.what₂ A.fam.μ0).good.s_pos I.hG0 _
  biv := fun y hy j => biv_def A hOk hsep P0 ψ0 Pk.Zs Pk.stable Pk.inBlock Pk.core.base.toIndefRows _ I.h11 y hy j
  borderedMinorImage := twisted_place_eta_sum_le A P0 ψ0 Pk.Zs (hOk.what₂ A.fam.μ0).good.s_pos Pk.core.base.toIndefRows I.bd I.hN I.dg I.dg_pos I.dg_dvd
  twisted_third_sum_le := Formalism.DivisorInequality.places_ell_weighted_sum_le_one K _
  El3 := I.El3
  L3main := I.L3main
  errB := I.errB
  Q := I.Q
  de0 := I.de0
  deQ := I.deQ
  Q1 := I.Q1
  Qb := I.Qb
  la_le := I.la_le
  constant_ge_twenty_eight := I.constant_ge_twenty_eight
end Inputs
section Corollary
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
end Corollary
end Formalism.L2.DIV


