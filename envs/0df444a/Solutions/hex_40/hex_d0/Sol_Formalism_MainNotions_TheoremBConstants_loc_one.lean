-- Prove2me | solution 1 for Formalism.MainNotions.TheoremBConstants.loc_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:20:20.788202+00:00
-- url     : https://prove2.me/submissions/c967de7a-2356-4698-9c89-83eb0e70bcd0

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_96.hex_ed.Def_Formalism_FlagUnipotentLattices_BlockMinorAbsoluteFromExplicit
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesPt
import Definitions.hex_b8.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_TheoremBConstants
import Theorems.hex_a8.hex_0a.Thm_Formalism_MainNotions_TheoremBConstants_bp_in_frame
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_TheoremBConstants_prod_one_add_pow
import Theorems.hex_53.hex_3e.Thm_Formalism_MainNotions_TheoremBConstants_hs_bound
import Theorems.hex_8d.hex_76.Thm_Formalism_MainNotions_TheoremBConstants_OrbInt_smul
import Theorems.hex_82.hex_6d.Thm_Formalism_MainNotions_TheoremBConstants_jNorm2_le_one_of_alt
import Theorems.hex_83.hex_85.Thm_Formalism_MainNotions_TheoremBConstants_KKc_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ad.hex_ff.Thm_Formalism_MainNotions_BesselShellMomentBounds_coef_smul
import Theorems.hex_37.hex_27.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_smul
import Theorems.hex_1a.hex_23.Thm_Formalism_MainNotions_BesselShellMomentBounds_jNorm2_smul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TheoremBConstants
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates Formalism.MainNotions.BesselShellMomentBounds
namespace Formalism.MainNotions.TheoremBConstants
theorem _root_.solution (D : D7) (Ch Cg Cg1 Cq Cgf Cf Cb1 Cb2 : ℝ)
    (Near : (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → (Fin (2 * D.R.rS + D.R.k + 1) → ℝ) → Prop)
    (hFr : FrameBesselBound D Cgf Cf) (hBp : BpAll D Ch Cg Cb2 Near) (h92 : BesselConjugatesEveryCell D Ch Cg1 Cq Cb1)
    (hX : ExFamC D Ch Cg1 Cq)
    (L : LocBessel D.R.k D.R.rS) (lam0 : Fin (2 * D.R.rS + D.R.k + 1) → ℝ)
    (f : Mx D.R.k D.R.rS → (L.Wq →L[ℂ] L.Wp)) (μsec : ℂ → Matrix (Fin (D.R.k + 1)) (Fin (D.R.k + 1)) ℂ)
    (ka b : ℝ) (hb : 0 < b) (hL : LocOk D Ch Cg L lam0 ka b ka) (hL1 : LocOk0 D Ch Cg1 L lam0 ka b ka)
    (hf : IsKFinCoefH L.σ f) (hsec : IsSection D.R.k D.R.rS L.z L.z' μsec)
    (N : Fin (D.R.rS + 1) → ℕ) (s : Fin (D.R.rS + 1) → ℝ) (hs : ∀ l, 0 ≤ s l)
    (hR : BesselRangeNearParameter D Cg1 Cq L lam0 (2 * ∑ l, N l))
    (hLc : LocOk D Ch Cg1 L lam0 ka b ka)
    (hF2 : ((D.R.rS + 1 : ℕ) : ℝ) * (l1 L.lam lam0 + (((D.R.rS + 1) * (2 * ∑ l, N l) : ℕ) : ℝ)) ≤
      hNC L.ε lam0 / (Cq * Real.sqrt ((2 * D.R.rS + 2 : ℕ) : ℝ)))
    (hNear : ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
      ∑ t, |(ν t : ℝ)| ≤ ((D.R.rS + 1) * (2 * ∑ l, N l) : ℕ) →
      Near (L.lam + fun a => (ν a : ℝ)) lam0 ∧ GapFr D Cgf L.ε (L.lam + fun a => (ν a : ℝ)))
    (γ : Point ℂ (D.R.rS + 1)) (hG : Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ ≠ 0) :
    ENNReal.ofReal ((∏ l, (1 + s l * ‖Dpt γ l‖ ^ 2) ^ N l) ^ 2 *
        ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ) * orbSq L f γ ≤
      ENNReal.ofReal ((∏ l, (1 + s l * b ^ (2 * Cb1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2)) ^ N l) ^ 2 *
        KKc D Cf Cb2 ka b (Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ)) * jNorm2 L f μsec := by
  classical
  have hka : 0 < ka := hL.2.2.2.2.2.1.2.2.2.1
  set nγ := ptWeight D.R.k D.R.rS (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ with hnγ
  set KK := KKc D Cf Cb2 ka b (Gpt (Tz D.R.k D.R.rS L.z) (Tz D.R.k D.R.rS L.z') γ) with hKK
  set Qv := ∏ l, (1 + s l * ‖Dpt γ l‖ ^ 2) ^ N l with hQv
  set B2 := b ^ (2 * Cb1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2) with hB2
  set S := ∏ l, (1 + s l * B2) ^ N l with hS
  have hKKpos : 0 < KK := KKc_pos D Cf Cb2 ka b _ hka hb
  have hB2pos : 0 < B2 := Real.rpow_pos_of_pos hb _
  have hSpos : 0 < S := Finset.prod_pos fun l _ => pow_pos (by have := hs l; positivity) _
  have h0N := hNear 0 (by simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero]; exact Nat.cast_nonneg _)
  have hlam0 : (L.lam + fun a => (((0 : Fin (2 * D.R.rS + D.R.k + 1) → ℤ) a : ℤ) : ℝ)) = L.lam := by
    ext a; simp
  rw [hlam0] at h0N
  have hbase := bp_in_frame D Ch Cg Cgf Cf Cb2 Near hFr hBp L lam0 f μsec ka b hL h0N.1 h0N.2 hf hsec γ hG
  by_cases hn : 0 < nγ
  swap
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_lt.1 hn)), zero_mul]
    exact bot_le
  by_cases htop : jNorm2 L f μsec = ⊤
  · rw [htop, ENNReal.mul_top (by simpa using mul_pos (pow_pos hSpos 2) hKKpos)]
    exact le_top
  by_cases h0 : jNorm2 L f μsec = 0
  · rw [h0, mul_zero] at hbase ⊢
    rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc, nonpos_iff_eq_zero.1 hbase, mul_zero]
  set J := jNorm2 L f μsec with hJ
  have hJr : 0 < J.toReal := ENNReal.toReal_pos h0 htop
  set c : ℝ := Real.sqrt (J.toReal)⁻¹ with hc
  have hc2 : ‖(c : ℂ)‖ ^ 2 = (J.toReal)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (inv_nonneg.2 hJr.le)]
  have hcJ : ENNReal.ofReal (‖(c : ℂ)‖ ^ 2) = J⁻¹ := by
    rw [hc2, ENNReal.ofReal_inv_of_pos hJr, ENNReal.ofReal_toReal htop]
  have h1 : jNorm2 L (fun x => (c : ℂ) • f x) μsec = 1 := by
    rw [jNorm2_smul, hcJ]
    exact ENNReal.inv_mul_cancel h0 htop
  obtain ⟨Hν, i1, i2, i3, σν, fν, hf0, hfam⟩ := hX L lam0 μsec ka b ka (2 * ∑ l, N l)
    (fun x => (c : ℂ) • f x) (Or.inr rfl) hL1 hR hsec (coef_smul L L.σ c f hf) h1
  have h10 : jNorm2 L (fν 0) μsec = 1 := by rw [hf0]; exact h1
  let I := Fintype.piFinset (fun l : Fin (D.R.rS + 1) => Finset.range (N l + 1))
  have hI : ∀ κ ∈ I, ∑ l, κ l + ∑ l, κ l ≤ 2 * ∑ l, N l := by
    intro κ hκ
    have : ∑ l, κ l ≤ ∑ l, N l := Finset.sum_le_sum fun l _ => by
      have := Fintype.mem_piFinset.1 hκ l
      simp only [Finset.mem_range] at this
      omega
    omega
  have hex := fun (κ : Fin (D.R.rS + 1) → ℕ) (hκ : κ ∈ I) =>
    h92 L lam0 μsec ka b ka _ Hν σν fν (Or.inr rfl) hL1 hR hsec (fun ν hν => (hfam ν hν).2) h10 κ κ (hI κ hκ)
  choose! a ha using hex
  unfold orbSq
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun g => iSup_le fun μR => iSup_le fun νm => iSup_le fun hrep => ?_
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hrep
  set x := OrbInt L f g νm with hx
  let xν : (Fin (2 * D.R.rS + D.R.k + 1) → ℤ) → (L.Wq →L[ℂ] L.Wp) := fun ν => OrbInt L (fν ν) g νm
  have hx0 : xν 0 = (c : ℂ) • x := by
    show OrbInt L (fν 0) g νm = _
    rw [hf0, OrbInt_smul]
  set M := KK / nγ with hM
  have hM0 : 0 ≤ M := (div_pos hKKpos hn).le
  have hxν : ∀ ν : Fin (2 * D.R.rS + D.R.k + 1) → ℤ,
      ∑ t, |(ν t : ℝ)| ≤ ((D.R.rS + 1) * (2 * ∑ l, N l) : ℕ) → hsNormSq (xν ν) ≤ M := by
    intro ν hν
    obtain ⟨hHC, hDS, hKF, halt⟩ := hfam ν hν
    let Lν := withRep L _ hHC (Hν ν) (σν ν) hDS
    have hb' := bp_in_frame D Ch Cg Cgf Cf Cb2 Near hFr hBp Lν lam0 (fν ν) μsec ka b hL (hNear ν hν).1
      (hNear ν hν).2 hKF hsec γ hG
    have hle1 : jNorm2 L (fν ν) μsec ≤ 1 := jNorm2_le_one_of_alt D L _ μsec (halt.imp id And.left)
    have hsup : ENNReal.ofReal (hsNormSq (xν ν)) ≤ orbSq Lν (fν ν) γ := by
      unfold orbSq
      exact le_iSup_of_le g <| le_iSup_of_le μR <| le_iSup_of_le νm <| le_iSup_of_le ⟨hr1, hr2, hr3, hr4⟩ le_rfl
    have h3 : ENNReal.ofReal nγ * ENNReal.ofReal (hsNormSq (xν ν)) ≤ ENNReal.ofReal KK :=
      (mul_le_mul' le_rfl hsup).trans (hb'.trans ((mul_le_mul' le_rfl hle1).trans (le_of_eq (mul_one _))))
    rw [← ENNReal.ofReal_mul hn.le, ENNReal.ofReal_le_ofReal_iff hKKpos.le] at h3
    rw [hM, le_div_iff₀ hn, mul_comm]
    exact h3
  let β : (Fin (D.R.rS + 1) → ℕ) → ℝ := fun κ =>
    b ^ (Cb1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (∑ l, κ l + ∑ l, κ l : ℕ))
  have hβpos : ∀ κ, 0 < β κ := fun κ => Real.rpow_pos_of_pos hb _
  let y : (Fin (D.R.rS + 1) → ℕ) → (L.Wq →L[ℂ] L.Wp) := fun κ => (DpowPt κ γ * star (DpowPt κ γ)) • xν 0
  have hy : ∀ κ ∈ I, hsNormSq (y κ) ≤ β κ ^ 2 * M := by
    intro κ hκ
    obtain ⟨hfin, hsup, hsum, -, horb⟩ := ha κ hκ
    have e := horb hLc hF2 γ g μR νm hG hr1 hr2 hr3 hr4
    have hout : ∀ ν, ν ∉ hfin.toFinset → a κ ν = 0 := fun ν hν => by
      by_contra h
      exact hν (hfin.mem_toFinset.2 h)
    rw [tsum_eq_sum (s := hfin.toFinset) (fun ν hν => by rw [hout ν hν, zero_smul])] at e
    rw [tsum_eq_sum (s := hfin.toFinset) (fun ν hν => by rw [hout ν hν, norm_zero])] at hsum
    have h2 := hs_bound hfin.toFinset (a κ) xν M (fun ν hν => hxν ν
      ((hsup ν (hfin.mem_toFinset.1 hν)).trans (by exact_mod_cast Nat.mul_le_mul_left _ (hI κ hκ))))
    show hsNormSq ((DpowPt κ γ * star (DpowPt κ γ)) • OrbInt L (fν 0) g νm) ≤ _
    rw [e]
    exact h2.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg fun ν _ => norm_nonneg _) hsum 2) hM0)
  let cκ : (Fin (D.R.rS + 1) → ℕ) → ℝ := fun κ => ∏ l, ((N l).choose (κ l) : ℝ) * s l ^ κ l
  have hcκ0 : ∀ κ, 0 ≤ cκ κ := fun κ => Finset.prod_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hs l) _)
  have hQc : ((Qv : ℝ) : ℂ) = ∑ κ ∈ I, ((cκ κ : ℝ) : ℂ) * (DpowPt κ γ * star (DpowPt κ γ)) := by
    have h := prod_one_add_pow (R := ℂ) (fun l => (s l : ℂ) * (Dpt γ l * star (Dpt γ l))) N
    have e1 : ((Qv : ℝ) : ℂ) = ∏ l, (1 + (s l : ℂ) * (Dpt γ l * star (Dpt γ l))) ^ N l := by
      rw [hQv]
      push_cast
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [e1, h]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [cκ, DpowPt, star_prod, star_pow, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hβ : ∀ κ, β κ = B2 ^ (∑ l, κ l) := by
    intro κ
    show b ^ (Cb1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2 * (∑ l, κ l + ∑ l, κ l : ℕ)) = _
    rw [hB2, ← Real.rpow_natCast (b ^ (2 * Cb1 * ((2 * D.R.rS + 2 : ℕ) : ℝ) ^ 2)) (∑ l, κ l), ← Real.rpow_mul hb.le]
    congr 1
    push_cast
    ring
  have hSc : S = ∑ κ ∈ I, cκ κ * β κ := by
    have h := prod_one_add_pow (R := ℝ) (fun l => s l * B2) N
    rw [hS, h]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [hβ]
    simp only [cκ, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  have hexp : ((Qv : ℝ) : ℂ) • xν 0 =
      ∑ κ ∈ I, ((cκ κ * β κ : ℝ) : ℂ) • ((((β κ)⁻¹ : ℝ) : ℂ) • y κ) := by
    rw [hQc, Finset.sum_smul]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul, mul_assoc, mul_inv_cancel₀ (hβpos κ).ne', mul_one, mul_smul]
  have h4 := hs_bound I (fun κ => ((cκ κ * β κ : ℝ) : ℂ)) (fun κ => (((β κ)⁻¹ : ℝ) : ℂ) • y κ) M (by
    intro κ hκ
    rw [hsNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow]
    rw [inv_mul_le_iff₀ (pow_pos (hβpos κ) 2)]
    exact hy κ hκ)
  rw [← hexp, hsNormSq_smul, hx0, hsNormSq_smul, hc2, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
  have h5 : ∑ κ ∈ I, ‖((cκ κ * β κ : ℝ) : ℂ)‖ = S := by
    rw [hSc]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hcκ0 κ) (hβpos κ).le)]
  rw [h5] at h4
  have hreal : Qv ^ 2 * nγ * hsNormSq x ≤ S ^ 2 * KK * J.toReal := by
    calc Qv ^ 2 * nγ * hsNormSq x = (Qv ^ 2 * ((J.toReal)⁻¹ * hsNormSq x)) * (nγ * J.toReal) := by
          field_simp
      _ ≤ (S ^ 2 * M) * (nγ * J.toReal) := mul_le_mul_of_nonneg_right h4 (mul_pos hn hJr).le
      _ = S ^ 2 * KK * J.toReal := by
          rw [hM]; field_simp
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hn.le),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hKKpos.le)]
  exact ENNReal.ofReal_le_ofReal hreal
end Formalism.MainNotions.TheoremBConstants
