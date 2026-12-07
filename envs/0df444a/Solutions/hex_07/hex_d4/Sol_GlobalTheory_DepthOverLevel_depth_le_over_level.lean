-- Prove2me | solution 1 for GlobalTheory.DepthOverLevel.depth_le_over_level
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T02:35:26.401484+00:00
-- url     : https://prove2.me/submissions/aa6cb0eb-0add-488b-905b-49b220f88233

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_e7.hex_49.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_RPfVal
import Definitions.hex_f8.hex_ab.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SpanResCharNeBot
import Definitions.hex_38.hex_a7.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ConjugateMinimaInstance
import Definitions.hex_97.hex_a3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GramSpace
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_ea.hex_59.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepRun
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_b7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaGeneratorsLeastValueOverLevelPrimeStatement
import Definitions.hex_49.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsProductDataCopiesTrivialisationValuation
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_9b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitsInLevelPrime
import Definitions.hex_3a.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WeightOnDatum
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
import Definitions.hex_05.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaDepthLeScaledRuleValue
import Definitions.hex_80.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShortBasisUniformizationLattice
import Definitions.hex_84.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsUniformisedModelIntegralChartAtPointStatement
import Definitions.hex_8d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaLatticeDepthLeAtPlacesOverLevel
import Theorems.hex_ea.hex_eb.Thm_Formalism_L2_Pj_Crude_crv_vLa_char
import Theorems.hex_22.hex_4c.Thm_Formalism_L2_Pj_level_M
import Theorems.hex_a4.hex_bc.Thm_Formalism_L2_Pj_nval_of_ne
import Theorems.hex_ff.hex_81.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_H1algLink_ramOverZ_ne_zero
import Theorems.hex_31.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_RPfVal_prime_mem_iff
import Theorems.hex_82.hex_d1.Thm_GlobalTheory_DepthOverLevel_lattice_terms_le
import Theorems.hex_5f.hex_d9.Thm_GlobalTheory_DepthOverLevel_not_isUnit_of_vV_ne_zero
import Theorems.hex_31.hex_1f.Thm_GlobalTheory_DepthOverLevel_nusOf_of_mem
import Theorems.hex_ae.hex_91.Thm_GlobalTheory_DepthOverLevel_vLa_sWt
import Theorems.hex_09.hex_6d.Thm_GlobalTheory_DepthOverLevel_wtA_antitone
import Theorems.hex_51.hex_27.Thm_GlobalTheory_DepthRule_depth_le_scaled_value
import Theorems.hex_94.hex_6f.Thm_GlobalTheory_HalfGen_half_principal_and_split
import Theorems.hex_dd.hex_54.Thm_GlobalTheory_LevelSplit_splitsIn_level_prime
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_58.hex_fc.Thm_GlobalTheory_PowData_exists_powData
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_c1.hex_c3.Thm_GlobalTheory_PtTie_nrm_eq_nnW
import Theorems.hex_4f.hex_30.Thm_GlobalTheory_ShortBasisAt_exists_shortBasis
import Theorems.hex_31.hex_9a.Thm_GlobalTheory_T_exists_uniformisedModel_integralChart_at_point
import Theorems.hex_97.hex_06.Thm_GlobalTheory_T_theta_generators_least_value_over_level_prime
import Theorems.hex_49.hex_3d.Thm_GlobalTheory_WeightOnDatum_weight_on_datum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField IsLocalRing IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps.EtaleWeightGaps
open GlobalTheory.PtTie
open GlobalTheory GlobalTheory.DepthOverLevel
theorem solution : (∀ (p : ℕ) [Fact p.Prime], Pdiv.ChartF.HTFSt p) → ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (w : WeightFamilies.Wt D j) (c : ℝ), Oriented T EX → RunNum D w c → ∀ (la : HeightOneSpectrum (𝓞 T.Q.c.F)) (i : Fin 2), ((D.host.g i : ℕ) : 𝓞 T.Q.c.F) ∈ la.asIdeal → ∀ y : T.PtA j la, (recPJ h j hj).depth (sWt (recB h.toLawsCore) hinj EX w) w la y ≤ ((nusOf (recB h.toLawsCore) w (nuWt T w) la + c * (recPJ h j hj).phiC la y : ℝ) : EReal) := by
  intro hHT D T h j hj hinj EX w c hO hR la i hg y
  letI := T.Q.H.starRing
  obtain ⟨hlast, hn, hDg, hc0, hc⟩ := hR
  obtain ⟨S, io, e, ho, z, hz, hl, C, Pu, hC, hPu, hval⟩ := GlobalTheory.T.exists_uniformisedModel_integralChart_at_point D T h j hj la y
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible S.V
  obtain ⟨⟨Q, hQ⟩, -⟩ := GlobalTheory.PowData.exists_powData _ T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c S io z C Pu ϖ hϖ
  obtain ⟨r, Φ, M0, ⟨hΦ, b, hb1, hb2⟩, hr, hM0, hjm, hΦe⟩ :=
    GlobalTheory.ShortBasisAt.exists_shortBasis D T h j hj la S io e ho z hz (imgV y) hl C Pu ϖ hϖ Q hQ
  have hphi : (recPJ h j hj).phiC la (PtV.mk la ho z hz (imgV y) hl) = (recPJ h j hj).phiC la y := rfl
  rw [hphi] at hΦe
  have hM := h.toLawsCore.toLawsM
  obtain ⟨hDF, -, hpos, -, -, hf1, hr1, hrank⟩ := GlobalTheory.WeightOnDatum.weight_on_datum D T.toCore hM.pins j hj w
  have hD1 := (hpos hlast).2
  have hpq := ((GlobalTheory.PinNum.numerics_of_pins D T.Q hM.pins).2.2.2.2.2.2 j hj).1
  obtain ⟨-, hst, hMb, -⟩ := GlobalTheory.HalfGen.half_principal_and_split D T.toCore hM EX
  have hMb := hMb hO
  have hnab : IsNab (T.Q.Xo j) T.Q.c (T.nab j) := by
    obtain ⟨st, hn⟩ := h.nabPin j hj
    have := GlobalTheory.PowGerm.starSt _ T.Q.H st hn.1
    subst this
    exact hn
  obtain ⟨i', hne, hMg, hMb', hα⟩ : ∃ i' : Fin 2, D.host.g i ≠ D.host.g i' ∧ T.Q.l.M = D.host.g i' * D.host.g i ∧
      T.Q.l.Mb = Ideal.span {piBarO EX i * piBarO EX i'} ∧
      star (piBarO EX i) * star (piBarO EX i') = EX.piG 0 * EX.piG 1 := by
    have hs : ∀ k, star (piBarO EX k) = EX.piG k := fun k => by rw [← (hst k).1, star_star]
    have hLM := level_M T.toCore hM
    fin_cases i
    · exact ⟨1, D.host.g_ne, hLM.trans (mul_comm _ _), hMb, by rw [hs, hs]; rfl⟩
    · exact ⟨0, D.host.g_ne.symm, hLM, by rw [hMb, mul_comm]; rfl, by rw [hs, hs, mul_comm]; rfl⟩
  have hres : resCharOf la = D.host.g i := (RPfVal.prime_mem_iff la (D.host.g_prime i)).1 hg
  have hvg : vV S.V ((D.host.g i : ℕ) : S.Fr) = (e : ℤ) * ramOverZ la := by
    rw [← map_natCast io, ho.2, ← hres, Crude.crv_vLa_char]
  have hnu : ¬ IsUnit ((D.host.g i : ℕ) : S.V) := by
    refine not_isUnit_of_vV_ne_zero S _ ?_
    rw [hvg]
    exact mul_ne_zero (Nat.cast_ne_zero.2 ho.1.ne') (Nat.cast_ne_zero.2 (H1algLink.ramOverZ_ne_zero la))
  have hsp := GlobalTheory.LevelSplit.splitsIn_level_prime D i
  have hg' : (0 : ℝ) < D.host.g i' := by exact_mod_cast (D.host.g_prime i').pos
  have he : (0 : ℝ) < e := by exact_mod_cast ho.1
  have hnr : 2 * D.R.r ≤ w.n := le_trans (by nlinarith) hn
  have hDM : (WeightAlgebra.DF w : ℝ) * M0 < D.host.g i' := by
    by_cases hlt : j < D.R.m
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hM0 (Nat.cast_nonneg _)) (hc hlt i').1
    · rw [(hjm (not_lt.1 hlt)).1, mul_zero]; exact hg'
  have hA := GlobalTheory.T.theta_generators_least_value_over_level_prime hHT _ T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c (T.nab j) hnab (h.thTot j hj) S io z C hC
    Pu hPu hz ϖ hϖ Q hQ Φ M0 r b hΦ hb1 hb2 (D.host.g i) (D.host.g i') (D.host.g_prime i) (D.host.g_prime i') hne hMg
    (piBarO EX i) (piBarO EX i') (hst i).2 (hst i').2 hMb' hsp.1 hsp.2 hnu (wtA w) w.n e
    (wtA_antitone w) (by rw [hpq]; exact hnr) (by omega) ho.1
    (by rw [hDF]; have := hDg i; omega) (by rw [hDF]; exact hDg i') (by rw [hDF]; exact hDM)
  obtain ⟨hs0, hnn0, hsv⟩ := vLa_sWt (recB h.toLawsCore) hinj EX w la i hg
  have hN : nval S.V e (∏ τ : D.host.E →+* ℂ, (io (embK T.Q.c τ (star (piBarO EX i) * star (piBarO EX i')))) ^
      (∑ k : Fin ((T.Q.Dw j).mult τ), wtA w (τ, k))) =
      (((vLa la ((sWt (recB h.toLawsCore) hinj EX w : 𝓞 T.Q.c.F) : T.Q.c.F) : ℤ) : ℝ) : EReal) := by
    have h1 : (∏ τ : D.host.E →+* ℂ, (io (embK T.Q.c τ (star (piBarO EX i) * star (piBarO EX i')))) ^
        (∑ k : Fin ((T.Q.Dw j).mult τ), wtA w (τ, k))) =
        io ((nnW (recB h.toLawsCore) hinj EX w : 𝓞 T.Q.c.F) : T.Q.c.F) := by
      rw [← GlobalTheory.PtTie.nrm_eq_nnW D T h j hj hinj EX w, hα]
      unfold nrm
      simp only [map_prod, map_pow]
    rw [h1, nval_of_ne ((map_ne_zero io).2 hnn0), ho.2]
    refine congrArg (fun x : ℝ => (x : EReal)) ?_
    rw [Int.cast_mul, Int.cast_natCast, mul_div_cancel_left₀ _ he.ne']
    exact congrArg (fun x : ℤ => (x : ℝ)) hsv.symm
  rw [hN, hDF, hpq, hvg] at hA
  have hdep : (recPJ h j hj).depth (sWt (recB h.toLawsCore) hinj EX w) w la y ≤
      (⨅ f ∈ T.th j w, nval S.V e (evI z f)) +
        (((vLa la ((sWt (recB h.toLawsCore) hinj EX w : 𝓞 T.Q.c.F) : T.Q.c.F) : ℤ) : ℝ) : EReal) := by
    rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
    refine le_iInf₂ fun f hf => ?_
    rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _)), ← hval w f hf, add_comm]
    exact GlobalTheory.DepthRule.depth_le_scaled_value D T h j hj w hlast _ hs0 la y f hf
  refine hdep.trans (le_trans hA (EReal.coe_le_coe_iff.2 ?_))
  rw [nusOf_of_mem (recB h.toLawsCore) w _ la i hg, add_assoc, add_div]
  refine add_le_add (le_of_eq ?_) ?_
  · push_cast
    rw [mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ he.ne']
  · by_cases hlt : j < D.R.m
    · have hm := D.R.two_le_m
      have hf' : (0 : ℝ) < D.R.f := by exact_mod_cast hf1
      have hm' : (0 : ℝ) < D.R.m := by exact_mod_cast (by omega : 0 < D.R.m)
      refine lattice_terms_le (rr0 D) (2 * D.R.f * D.R.m) _ Φ e w.n _ r _ _ c ?_ (by positivity) he hΦ hΦe
        (Nat.cast_nonneg _) (by exact_mod_cast (by omega : D.R.r ≤ w.n)) (Nat.cast_nonneg _) (by exact_mod_cast hr)
        (by exact_mod_cast hD1) hg' (hc hlt i').2
      unfold rr0
      have hd : (0 : ℝ) < |(NumberField.discr D.host.E : ℝ)| :=
        abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero _))
      have hk : (0 : ℝ) < Module.finrank ℚ D.host.E := by exact_mod_cast Module.finrank_pos
      positivity
    · have h0 : (recPJ h j hj).phiC la y = 0 := by
        unfold WeightAlgebra.PJ.phiC
        rw [if_neg hlt]
      rw [h0, (hjm (not_lt.1 hlt)).2]
      simp
