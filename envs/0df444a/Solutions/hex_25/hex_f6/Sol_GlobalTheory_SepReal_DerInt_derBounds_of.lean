-- Prove2me | solution 1 for GlobalTheory.SepReal.DerInt.derBounds_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:35.018045+00:00
-- url     : https://prove2.me/submissions/e5b1ac11-8aff-4d93-a87c-6e4d00832e25

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_41.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TranslateCoefficientDerivativeIntegralBoundsOfLa
import Theorems.hex_54.hex_5f.Thm_GlobalTheory_SepReal_DerInt_taylor_der
import Theorems.hex_7c.hex_e6.Thm_GlobalTheory_SepReal_DerInt_coef_hasDerivAt
import Theorems.hex_a2.hex_fe.Thm_GlobalTheory_SepReal_DerInt_hsn_exp_le
import Theorems.hex_4a.hex_8c.Thm_GlobalTheory_SepReal_DerInt_hsn_pos
import Theorems.hex_ef.hex_1a.Thm_GlobalTheory_SepReal_DerInt_const_le
import Theorems.hex_d6.hex_cc.Thm_GlobalTheory_SepReal_DerInt_mem_mul
import Theorems.hex_15.hex_91.Thm_GlobalTheory_SepReal_DerInt_mem_inv
import Theorems.hex_82.hex_93.Thm_GlobalTheory_SepReal_DerInt_inner_rep
import Theorems.hex_7c.hex_f5.Thm_GlobalTheory_SepReal_DerInt_rep_mul_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_c1.hex_48.Thm_GlobalTheory_SmLinSub_conj_mem_lie
import Theorems.hex_43.hex_07.Thm_GlobalTheory_SmLinSub_dR_mem
import Theorems.hex_72.hex_6b.Thm_GlobalTheory_SmLinSub_dR_rep
import Theorems.hex_d2.hex_83.Thm_GlobalTheory_SmLinSub_exp_mem
import Theorems.hex_a0.hex_34.Thm_GlobalTheory_SmLinSub_isUnit_of_mem
import Theorems.hex_08.hex_70.Thm_GlobalTheory_SmLinSub_rep_mem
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
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.DerInt
namespace GlobalTheory.SepReal.DerInt
theorem _root_.solution : EmbLaws → PowInt → DecPow → LieBound → DerBounds := by
  intro hE hP hD hL C₀ hC₀
  refine ⟨100 + 50 * C₀, by positivity, ?_⟩
  intro n e ε lam ε' mu B hpar H H' _ _ _ _ π σ hπ hσ v₀ hv₀ g₀ hg₀ hgn X hX hX1
  obtain ⟨hmapH, hmul, hcont, hinv, hcol, hstab, hlie, hexp, hsnH, hsnL, hcolle, hUJ, hsub⟩ := hE n e ε ε' hpar.signs
  haveI : CompleteSpace H := hπ.1
  have hU : IsURepOn (UJset ε) π := hπ.2.2.1
  have hU' : IsURepOn (Formalism.QuantumDeterminants.UH (Jm ε)) π := hU
  have hJ : IsUnit (Jm ε) := ⟨⟨Jm ε, Jm ε, Jm_mul_self ε, Jm_mul_self ε⟩, rfl⟩
  have hn3 := hpar.three_le
  have hgap : GapAtLeast ε lam (1000 * (((n + 1 : ℕ)) : ℝ) ^ 3) := by push_cast; exact hpar.gap
  have hDe := hD (n + 1) ε lam B (by omega) hpar.hlam hgap hpar.bound.1 H π hπ v₀ hv₀
  obtain ⟨hsm0, hLw⟩ := hL (n + 1) ε lam B (by omega) hpar.hlam hgap hpar.bound.1 H π hπ v₀ hv₀
  push_cast at hDe hLw

  set m : ℝ := (n : ℝ) + 1 with hm
  have hm4 : 4 ≤ m := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    linarith
  set R := hsn g₀ with hR
  set X' := embL e X with hX'def
  have hX' : X' ∈ lieOf (Jm ε) := hlie X hX
  have hX'n : hsn X' ≤ 1 := by rw [hX'def, hsnL]; exact hX1
  set v := π g₀ v₀ with hv
  have hsmv : SmV (lieOf (Jm ε)) π v := GlobalTheory.SmLinSub.rep_mem hJ hU' hsm0 hg₀
  set d1 := dR π X' v with hd1
  have hsm1 : SmV (lieOf (Jm ε)) π d1 := GlobalTheory.SmLinSub.dR_mem hJ hU' hsmv hX'
  set d2 := dR π X' d1 with hd2
  have hv1 : ‖v‖ = 1 := by rw [hv, hU.2.1 g₀ hg₀]; exact hv₀.1
  have hR1 : 1 ≤ R := (hUJ g₀ hg₀).1.trans (hcolle g₀)
  have hRi : hsn g₀⁻¹ = R := (hUJ g₀ hg₀).2
  have hB : 500 * m ^ 3 ≤ B := by
    obtain ⟨i, hi⟩ := hpar.neg
    have h1 := hpar.gap (e none) (e (some i)) (by rw [hpar.signs.1, hpar.signs.2 i, hi]; decide)
    have ha := hpar.bound.1 (e none)
    have hb := hpar.bound.1 (e (some i))
    have := abs_sub (lam (e none)) (lam (e (some i)))
    linarith
  have hB1 : 1 ≤ B := by
    have : (4 : ℝ) ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ (by norm_num) hm4 3
    linarith
  have hLm : m + 3 ≤ 8 * m * B := by nlinarith
  have hM2 : ‖d2‖ ≤ ((8 * m * B) ^ 2 * R ^ 2) ^ 2 := by
    set X'' := g₀⁻¹ * X' * g₀ with hX''def
    have hX'' : X'' ∈ lieOf (Jm ε) := GlobalTheory.SmLinSub.conj_mem_lie hJ hg₀ hX'
    have e1 : d1 = π g₀ (dR π X'' v₀) := GlobalTheory.SmLinSub.dR_rep hJ hU' hsm0 hg₀ hX'
    have hsm0' := GlobalTheory.SmLinSub.dR_mem hJ hU' hsm0 hX''
    have e2 : d2 = π g₀ (dR π X'' (dR π X'' v₀)) := by
      rw [hd2, e1]; exact GlobalTheory.SmLinSub.dR_rep hJ hU' hsm0' hg₀ hX'
    have hb := hLw [X'', X''] (by simp [hX'']) (by simp)
    have hX''n : hsn X'' ≤ R ^ 2 := by
      have h1 := hsub (g₀⁻¹ * X') g₀
      have h2 := hsub g₀⁻¹ X'
      rw [hRi] at h2
      have h0 : 0 ≤ hsn X' := Real.sqrt_nonneg _
      have h0' : 0 ≤ R := Real.sqrt_nonneg _
      calc hsn X'' ≤ hsn (g₀⁻¹ * X') * R := h1
        _ ≤ R * hsn X' * R := by gcongr
        _ ≤ R * 1 * R := by gcongr
        _ = R ^ 2 := by ring
    rw [e2, hU.2.1 g₀ hg₀]
    simp only [List.foldr, List.map, List.prod_cons, List.prod_nil, mul_one] at hb
    have h0 : 0 ≤ hsn X'' := Real.sqrt_nonneg _
    calc _ ≤ _ := hb
      _ ≤ ((8 * m * B) ^ 2 * R ^ 2) * ((8 * m * B) ^ 2 * R ^ 2) := by gcongr
      _ = _ := by ring

  set M2 := ((8 * m * B) ^ 2 * R ^ 2) ^ 2 with hM2def
  set K0 := (Real.sqrt m + 3) * R ^ 2 with hK0
  have hK0p : 0 < K0 := by positivity
  set A := 20 * m ^ 2 with hAdef
  have hA0 : 0 ≤ A := by positivity
  set K1 := (2 + M2) * (Real.exp (50 * m ^ 3) * K0 ^ A) with hK1
  have hK1p : 0 ≤ K1 := by positivity
  have hpt : ∀ h : UJ ε', ‖⟪d1, π (embH e (umat h)) v⟫_ℂ‖ ≤ K1 * hsn (umat h) ^ (-A) := by
    intro h
    set b := embH e (umat h) with hbdef
    have hh : umat h ∈ UJset ε' := h.2
    have hb : b ∈ UJset ε := hmapH _ hh
    have hhpos : 0 < hsn (umat h) := hsn_pos (by omega) _ (Units.isUnit _)
    have hbn : hsn (umat h) ≤ hsn b := by
      have := hsnH (umat h)
      have h0 : 0 ≤ hsn b := Real.sqrt_nonneg _
      nlinarith
    have hbpos : 0 < hsn b := hhpos.trans_le hbn
    set E := Real.exp (50 * m ^ 3) * (hsn b / K0) ^ (-A) with hEdef
    have hE0 : 0 < E := by positivity
    have hcoef : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖⟪π (NormedSpace.exp (t • X')) v, π b v⟫_ℂ‖ ≤ E ^ 2 := by
      intro t ht
      have ha : NormedSpace.exp (t • X') ∈ UJset ε := GlobalTheory.SmLinSub.exp_mem hX' t
      have ha' : NormedSpace.exp ((-t) • X') ∈ UJset ε := GlobalTheory.SmLinSub.exp_mem hX' (-t)
      have hst : (-t) • X' = t • -X' := by rw [neg_smul, smul_neg]
      have haa : NormedSpace.exp ((-t) • X') * NormedSpace.exp (t • X') = 1 := by
        rw [hst]; exact GlobalTheory.SmLinSub.expS_neg_mul X' t
      have haa' : NormedSpace.exp (t • X') * NormedSpace.exp ((-t) • X') = 1 := by
        rw [hst]; exact GlobalTheory.SmLinSub.expS_mul_neg X' t
      have hd := (Matrix.isUnit_iff_isUnit_det g₀).1 (GlobalTheory.SmLinSub.isUnit_of_mem hJ hg₀)
      have hgi := mem_inv hg₀
      have hc : NormedSpace.exp ((-t) • X') * b ∈ UJset ε := mem_mul ha' hb
      have hc'' : g₀⁻¹ * (NormedSpace.exp ((-t) • X') * b) * g₀ ∈ UJset ε := mem_mul (mem_mul hgi hc) hg₀
      have e1 : ⟪π (NormedSpace.exp (t • X')) v, π b v⟫_ℂ = ⟪v, π (NormedSpace.exp ((-t) • X') * b) v⟫_ℂ := by
        rw [← inner_rep hU ha' (π _ v) (π b v), ← rep_mul_apply hU ha' ha, haa, hU.1.1, ← rep_mul_apply hU ha' hb]
        rfl
      have e2 : ⟪v, π (NormedSpace.exp ((-t) • X') * b) v⟫_ℂ =
          ⟪v₀, π (g₀⁻¹ * (NormedSpace.exp ((-t) • X') * b) * g₀) v₀⟫_ℂ := by
        rw [hv, ← inner_rep hU hgi (π g₀ v₀), ← rep_mul_apply hU hgi hg₀, nonsing_inv_mul _ hd, hU.1.1,
          ← rep_mul_apply hU hc hg₀, ← rep_mul_apply hU hgi (mem_mul hc hg₀), ← Matrix.mul_assoc]
        rfl
      have hsa : hsn (NormedSpace.exp (t • X')) ≤ Real.sqrt m + 3 := by
        have := hsn_exp_le X' t (abs_le.2 ⟨by linarith [ht.1], ht.2⟩) hX'n
        push_cast at this
        exact this
      have hbc : hsn b ≤ K0 * hsn (g₀⁻¹ * (NormedSpace.exp ((-t) • X') * b) * g₀) := by
        set c := NormedSpace.exp ((-t) • X') * b
        set c'' := g₀⁻¹ * c * g₀
        have eb : b = NormedSpace.exp (t • X') * (g₀ * c'' * g₀⁻¹) := by
          have : g₀ * c'' * g₀⁻¹ = c := by
            simp only [c'', ← Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.one_mul]
            rw [Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
          rw [this, ← Matrix.mul_assoc, haa', Matrix.one_mul]
        have h0 : 0 ≤ hsn c'' := Real.sqrt_nonneg _
        have h0a : 0 ≤ hsn (NormedSpace.exp (t • X')) := Real.sqrt_nonneg _
        have h0R : 0 ≤ R := Real.sqrt_nonneg _
        calc hsn b ≤ hsn (NormedSpace.exp (t • X')) * hsn (g₀ * c'' * g₀⁻¹) := by rw [eb]; exact hsub _ _
          _ ≤ hsn (NormedSpace.exp (t • X')) * (R * hsn c'' * R) := by
              gcongr
              calc hsn (g₀ * c'' * g₀⁻¹) ≤ hsn (g₀ * c'') * hsn g₀⁻¹ := hsub _ _
                _ ≤ R * hsn c'' * R := by rw [hRi]; gcongr; exact hsub _ _
          _ ≤ (Real.sqrt m + 3) * (R * hsn c'' * R) := by gcongr
          _ = K0 * hsn c'' := by rw [hK0]; ring
      have hlow : hsn b / K0 ≤ hsn (g₀⁻¹ * (NormedSpace.exp ((-t) • X') * b) * g₀) := by
        rw [div_le_iff₀ hK0p]; linarith
      have hE2 : E ^ 2 = Real.exp (100 * m ^ 3) * (hsn b / K0) ^ (-(40 * m ^ 2)) := by
        rw [hEdef, mul_pow, sq (Real.exp _), ← Real.exp_add, sq ((hsn b / K0) ^ (-A)),
          ← Real.rpow_add (div_pos hbpos hK0p), hAdef]
        congr 2 <;> ring
      rw [e1, e2, hE2]
      refine (hDe _ hc'').trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos hbpos hK0p) hlow (neg_nonpos.2 (by positivity)))
        (Real.exp_pos _).le
    have hone : ∀ t : ℝ, ‖⟪π (NormedSpace.exp (t • X')) v, π b v⟫_ℂ‖ ≤ 1 := by
      intro t
      have ha := GlobalTheory.SmLinSub.exp_mem hX' t
      calc _ ≤ ‖π (NormedSpace.exp (t • X')) v‖ * ‖π b v‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hU.2.1 _ ha, hU.2.1 _ hb, hv1]; norm_num
    have hτ0 : 0 < min 1 E := lt_min one_pos hE0
    have key := taylor_der (fun s : ℝ => ⟪π (NormedSpace.exp (s • X')) v, π b v⟫_ℂ)
      (fun s : ℝ => ⟪π (NormedSpace.exp (s • X')) d1, π b v⟫_ℂ) (fun s : ℝ => ⟪π (NormedSpace.exp (s • X')) d2, π b v⟫_ℂ)
      (min 1 E) M2 (fun t => coef_hasDerivAt hU hX' hsmv _ t) (fun t => coef_hasDerivAt hU hX' hsm1 _ t)
      (fun t ht => by
        rcases le_total 1 E with h1 | h1
        · rw [min_eq_left h1]; simpa using hone t
        · rw [min_eq_right h1]; exact hcoef t ht)
      (fun t ht => by
        have ha := GlobalTheory.SmLinSub.exp_mem hX' t
        calc _ ≤ ‖π (NormedSpace.exp (t • X')) d2‖ * ‖π b v‖ := norm_inner_le_norm _ _
          _ = ‖d2‖ := by rw [hU.2.1 _ ha, hU.2.1 _ hb, hv1, mul_one]
          _ ≤ M2 := hM2)
      hτ0 (min_le_left _ _)
    simp only [zero_smul, NormedSpace.exp_zero, hU.1.1, ContinuousLinearMap.one_apply] at key
    have hsplit : (hsn b / K0) ^ (-A) = K0 ^ A * hsn b ^ (-A) := by
      rw [Real.rpow_neg (div_nonneg hbpos.le hK0p.le), Real.div_rpow hbpos.le hK0p.le, inv_div, div_eq_mul_inv,
        ← Real.rpow_neg hbpos.le]
    have hmono : hsn b ^ (-A) ≤ hsn (umat h) ^ (-A) := Real.rpow_le_rpow_of_nonpos hhpos hbn (by linarith)
    have hM20 : 0 ≤ M2 := by positivity
    calc _ ≤ (2 + M2) * min 1 E := key
      _ ≤ (2 + M2) * E := by gcongr; exact min_le_right _ _
      _ = K1 * hsn b ^ (-A) := by rw [hEdef, hsplit, hK1]; ring
      _ ≤ K1 * hsn (umat h) ^ (-A) := by gcongr

  have hcontF : Continuous (fun h : UJ ε' => ⟪d1, π (embH e (umat h)) v⟫_ℂ) := by
    have hum : Continuous (fun h : UJ ε' => umat h) := Units.continuous_val.comp continuous_subtype_val
    have h1 : Continuous (fun h : UJ ε' => π (embH e (umat h)) v) :=
      (hU.2.2 v).comp_continuous (hcont.comp hum) (fun h => hmapH _ h.2)
    exact continuous_const.inner h1
  have hAn : 4 * (n : ℝ) ^ 2 + 1 ≤ A := by rw [hAdef, hm]; nlinarith
  obtain ⟨hInt, hIle⟩ := hP n ε' A (by omega) hAn
  have hIntK : Integrable (fun h : UJ ε' => K1 * hsn (umat h) ^ (-A)) (muG ε') := hInt.const_mul K1
  refine ⟨hIntK.mono' hcontF.aestronglyMeasurable (ae_of_all _ hpt), ?_⟩
  have hvol : 0 ≤ (muG ε' (nbh ε' (1 / 4))).toReal := ENNReal.toReal_nonneg
  have hcst := const_le C₀ hC₀ m (8 * m * B) R hm4 hLm hR1 hgn
  have hmn : m - 1 = n := by rw [hm]; ring
  rw [hmn] at hcst
  calc ∫ h, ‖⟪d1, π (embH e (umat h)) v⟫_ℂ‖ ∂muG ε' ≤ ∫ h, K1 * hsn (umat h) ^ (-A) ∂muG ε' :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hIntK (ae_of_all _ hpt)
    _ = K1 * ∫ h, hsn (umat h) ^ (-A) ∂muG ε' := integral_const_mul _ _
    _ ≤ K1 * (Real.exp (10 * (n : ℝ) ^ 2) * (muG ε' (nbh ε' (1 / 4))).toReal) := by gcongr
    _ = (K1 * Real.exp (10 * (n : ℝ) ^ 2)) * (muG ε' (nbh ε' (1 / 4))).toReal := by ring
    _ ≤ big (100 + 50 * C₀) n B * (muG ε' (nbh ε' (1 / 4))).toReal := by
        gcongr
        rw [hK1, hM2def, hK0, hAdef]
        unfold big
        rw [← hm]
        exact hcst
    _ = _ := by ring
end GlobalTheory.SepReal.DerInt
