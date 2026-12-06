-- Prove2me | solution 1 for GlobalTheory.BlockTh.theta_family_block
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:04:45.049158+00:00
-- url     : https://prove2.me/submissions/c5bb1b1c-3807-4fb8-b12e-566b27a242f8

import Mathlib
import Definitions.hex_19.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IsBlockProd
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_bf.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupGenTies
import Definitions.hex_4b.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ThetaWeightBounds
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_14.hex_27.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_WeightFloorInequalities
import Definitions.hex_e2.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_TorusFrame
import Definitions.hex_62.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_IntegralValueOfChartValues
import Definitions.hex_b1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SupBoundsLeGeneratorConstantMulSizeStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardLatticeQuotientHalfLevelStatement
import Definitions.hex_37.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortFiniteGeneratorsThetaLatticeStatement
import Definitions.hex_67.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_LogSupNormThetaGeneratorLeStatement
import Definitions.hex_e7.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBlockProductMemIntegralHarmonicStatement
import Definitions.hex_f7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortThetaFamilyWithBlockPolynomialRules
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_26.hex_76.Thm_Formalism_MainNotions_StandardLattice_finrank_host
import Theorems.hex_11.hex_90.Thm_GlobalTheory_BlockTh_span_sum_elim
import Theorems.hex_03.hex_42.Thm_GlobalTheory_T_card_lattice_quotient_half_level
import Theorems.hex_85.hex_8b.Thm_GlobalTheory_T_exists_blockProduct_mem_integralHarmonic
import Theorems.hex_42.hex_30.Thm_GlobalTheory_T_exists_short_finite_generators_thetaLattice
import Theorems.hex_63.hex_97.Thm_GlobalTheory_T_log_supNorm_thetaGenerator_le
import Theorems.hex_28.hex_2c.Thm_GlobalTheory_T_supBounds_le_generatorConstant_mul_size
import Theorems.hex_ad.hex_d3.Thm_GlobalTheory_thetaRule_exists_and_eval
import Theorems.hex_12.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_DF_wtA_le
import Theorems.hex_13.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_lastPos_wtA
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000

section
noncomputable section
open Formalism.BasicNotions MvPolynomial NumberField IsDedekindDomain
namespace Formalism.L2.Geo
end Formalism.L2.Geo
end
end
section
noncomputable section
namespace GlobalTheory.BlockTh
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn GlobalTheory.BlockTh GlobalTheory.EtaAn ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
private theorem span_range_sum_elim_eq_thAll {D : D7} {Pr : ModuliIntegralCharts.Prov D} {j : ℕ} (B : WeightFamilies.Prov D) (X : PJ D B Pr j)
    (w : WeightFamilies.Wt D j) {N M' : ℕ} {ι : Type} (w0 : Fin N → B.Cusp j w) (v : ι → B.Cusp j w) (e : Fin M' ≃ Fin N ⊕ ι)
    (h0 : Submodule.span (𝓞 B.KO) (Set.range w0) = X.thAll w) (hv : ∀ q, v q ∈ X.thAll w) :
    Submodule.span (𝓞 B.KO) (Set.range (fun k => Sum.elim w0 v (e k))) = X.thAll w := by
  rw [show Set.range (fun k => Sum.elim w0 v (e k)) = Set.range (Sum.elim w0 v) from
    EquivLike.range_comp (Sum.elim w0 v) e]
  exact span_sum_elim _ w0 v h0 hv
end GlobalTheory.BlockTh
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockTh
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn GlobalTheory.BlockTh GlobalTheory.EtaAn ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
theorem solution : Formalism.MainNotions.ModuliIntegralCharts.H1.ChartIndepSt2 → ∀ (D : D7) (T : Top D) (h : LawsP T), GamAt T.toCore → ∀ (large₂ : SizeData₂ D) (j : ℕ) (hj : InR D j) (w : WeightFamilies.Wt D j), ReciprocityTheory.ChartRestriction.G.PullbackSections.SupBoundPageRows D large₂ w → 2 ≤ large₂.sc.L → D.R.r ≤ w.n → w.LastPos → D.R.f * D.R.r * (D.R.r + 1) ≤ 2 * w.n → ∃ (N : ℕ) (w0 : Fin N → (recB h.toLawsCore).Cusp j w) (P₁ : MvPolynomial (LtN (T.Q.Dw j) w.n) T.Q.c.F), P₁ ∈ harmA T.Q.c (wtA w) w.n ∧ IsBlockProd P₁ ∧ ContainsTh (T.Q.Xo j) T.Q.c (T.nab j) 1 P₁ (fun k => ((w0 k).1 : T.R j)) ∧ (fun (B : WeightFamilies.Prov D) (X : PJ D B T.G.P j) (w1 : Fin N → B.Cusp j w) => Submodule.span (𝓞 B.KO) (Set.range w1) = X.thAll w) (recB h.toLawsCore) (recPJ h j hj) w0 ∧ N ≤ 2 * ((D.host.g 0 * D.host.g 1) ^ (D.R.f * D.R.r * w.n) * (Module.finrank ℚ (recB h.toLawsCore).KO * (1 + WeightAlgebra.DF w) ^ (D.R.f * D.R.r * w.n))) ∧ ∀ k σ, Real.log ((recB h.toLawsCore).supN j w σ (w0 k)) ≤ 400 * Zb D large₂ * w.size + 3 * D.R.f * D.R.r * w.n * large₂.sc.L + 5 * Real.log (Module.finrank ℚ (recB h.toLawsCore).KO) + Real.log |((NumberField.discr (recB h.toLawsCore).KO : ℤ) : ℝ)| / Module.finrank ℚ (recB h.toLawsCore).KO + 2 := by
  intro hC D T h hG large₂ j hj w hP hL hr hlast hn
  obtain ⟨N0, w0, hspan, hN0, hsup0⟩ := GlobalTheory.T.exists_short_finite_generators_thetaLattice hC D T h hG large₂ j hj w hP hL hr hlast
  obtain ⟨-, ⟨hM, -⟩, -, hdat⟩ := h.toLawsCore.pins
  obtain ⟨hp, hq, -⟩ := hdat j hj
  have hpq : (T.Q.Dw j).p + (T.Q.Dw j).q = D.R.r := by
    rw [hp, hq]
    exact Formalism.L2.Geo.sigW_sum D hj.1 hj.2
  have hfE : I2.PT.f D.host.E = D.R.f := by
    dsimp only [I2.PT.f]
    rw [Formalism.MainNotions.StandardLattice.finrank_host D]
    omega
  have he : ∀ {m : ℕ} (g : Fin m → ℕ), Antitone g → ∀ i k : ℕ, i ≤ k → ext0 g k ≤ ext0 g i := by
    intro m g hg i k hik
    dsimp only [ext0]
    by_cases h1 : k < m <;> by_cases h2 : i < m
    · rw [dif_pos h1, dif_pos h2]
      exact hg (Fin.mk_le_mk.2 hik)
    · exact absurd (lt_of_le_of_lt hik h1) h2
    · rw [dif_neg h1]
      exact Nat.zero_le _
    · rw [dif_neg h1, dif_neg h2]
  have hanti : ∀ τ i k, i ≤ k → wtA w (τ, k) ≤ wtA w (τ, i) := by
    intro τ i k hik
    dsimp only [wtA]
    apply Finset.sum_le_sum
    intro t _
    apply add_le_add
    · split_ifs
      · exact he _ (w.aPlus_antitone t) i k hik
      · exact le_rfl
    · split_ifs
      · exact he _ (w.aM_anti t) i k hik
      · exact le_rfl
  obtain ⟨P, hPh, hPb, hPdeg, hPl1⟩ := GlobalTheory.T.exists_blockProduct_mem_integralHarmonic D.host.E T.Q.H (T.Q.Dw j) T.Q.l T.Q.c (wtA w) w.n hanti
    (by rw [hfE, hpq]; exact hn)
  have hdom : Dom (wtA w) w.n := dom_wtA w
  have hlp : LastPos (T.Q.Dw j) (wtA w) := ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf.lastPos_wtA h hj w hlast
  obtain ⟨_, hnab⟩ := h.nabPin j hj
  have hex : ∀ q : Fin w.n → LevQ (T.Q.Dw j) T.Q.l, ∃ f : T.R j,
      IsThRule (T.Q.Xo j) T.Q.c (T.nab j) (fun b => levRep (q b)) P f :=
    fun q => by
      obtain ⟨⟨f, hf, -⟩, -⟩ := GlobalTheory.thetaRule_exists_and_eval hC D.host.E T.Q.H (T.Q.Dw j) T.Q.l (T.Q.Xo j) T.Q.c
        (T.nab j) hnab (wtA w) w.n (fun b => levRep (q b)) P hPh
      exact ⟨f, hf⟩
  choose f hf using hex
  have hfC : ∀ q, f q ∈ cutR T.C j w := by
    intro q
    have h1 : f q ∈ T.C j w := h.thCusp j hj (wtA w) w.n hdom hlp (f q) ⟨fun b => levRep (q b), P, hPh, hf q⟩
    dsimp only [cutR]
    exact Submodule.mem_inf.2 ⟨h1, (Submodule.mem_iInf _).2 fun hn' => absurd hj hn'⟩
  let v : (Fin w.n → LevQ (T.Q.Dw j) T.Q.l) → (recB h.toLawsCore).Cusp j w := fun q =>
    (⟨f q, hfC q⟩ : cutR T.C j w)
  have hv1 : ∀ q, ((v q : cutR T.C j w) : T.R j) = f q := fun q => rfl
  obtain ⟨hfin, hcard⟩ := GlobalTheory.T.card_lattice_quotient_half_level D.host.E T.Q.H (T.Q.Dw j) T.Q.l
  let _ : Fintype (LevQ (T.Q.Dw j) T.Q.l) := Fintype.ofFinite _
  let e : Fin (N0 + Fintype.card (Fin w.n → LevQ (T.Q.Dw j) T.Q.l)) ≃ Fin N0 ⊕ (Fin w.n → LevQ (T.Q.Dw j) T.Q.l) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _).symm)
  let W : Fin (N0 + Fintype.card (Fin w.n → LevQ (T.Q.Dw j) T.Q.l)) → (recB h.toLawsCore).Cusp j w :=
    fun k => Sum.elim w0 v (e k)
  have hWq : ∀ q, W (e.symm (Sum.inr q)) = v q := by
    intro q
    simp only [W, Equiv.apply_symm_apply, Sum.elim_inr]
  refine ⟨_, W, P, hPh, hPb, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun q => e.symm (Sum.inr q), fun a b hab => Sum.inr_injective (e.symm.injective hab), fun q => ⟨f q, hf q, fun p y => ?_⟩⟩
    show (W (e.symm (Sum.inr q))).1 p y = _
    rw [hWq q, map_one, one_mul]
  · refine span_range_sum_elim_eq_thAll (recB h.toLawsCore) (recPJ h j hj) w w0 v e hspan fun q => ?_
    dsimp only [recPJ, mkX, spanIn]
    simp only [Submodule.mem_comap]
    exact Submodule.subset_span (show f q ∈ T.th j w from ⟨fun b => levRep (q b), P, hPh, hf q⟩)
  · have hfd : FD.fdeg D.host.E = D.R.f := by
      dsimp only [FD.fdeg]
      rw [Formalism.MainNotions.StandardLattice.finrank_host D]
      omega
    have hc : Fintype.card (Fin w.n → LevQ (T.Q.Dw j) T.Q.l) =
        (D.host.g 0 * D.host.g 1) ^ (D.R.f * D.R.r * w.n) := by
      rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard, hM, hpq, hfd, ← pow_mul]
    have hB1 : 0 < Module.finrank ℚ (recB h.toLawsCore).KO * (1 + WeightAlgebra.DF w) ^ (D.R.f * D.R.r * w.n) :=
      Nat.mul_pos Module.finrank_pos (pow_pos (by omega) _)
    have hGX := Nat.le_mul_of_pos_right ((D.host.g 0 * D.host.g 1) ^ (D.R.f * D.R.r * w.n)) hB1
    rw [hc]
    linarith
  · intro k σ
    obtain ⟨x, rfl⟩ : ∃ x, e.symm x = k := ⟨e k, e.symm_apply_apply k⟩
    rcases x with i | q
    · have h0 : W (e.symm (Sum.inl i)) = w0 i := by
        simp only [W, Equiv.apply_symm_apply, Sum.elim_inl]
      rw [h0]
      exact hsup0 i σ
    · rw [hWq q]
      have hs : (recB h.toLawsCore).supN j w σ (v q) = T.Ns j w σ (f q) := by
        change cutN T.C T.Ns j w σ (v q) = _
        dsimp only [cutN]
        rw [if_pos hj]
      rw [hs]
      have h2 : ((Formalism.MainNotions.WeightAlgebra.DF w : ℕ) : ℝ) = Formalism.MainNotions.WeightAlgebra.absA w := by
        dsimp only [Formalism.MainNotions.WeightAlgebra.DF, Formalism.MainNotions.WeightAlgebra.degP, Formalism.MainNotions.WeightAlgebra.absA]
        push_cast
        rfl
      have hDF : (Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w) : ℝ) ≤ Formalism.MainNotions.WeightAlgebra.absA w := by
        rw [← h2]
        exact_mod_cast ReciprocityTheory.ChartRestriction.G.PullbackSections.DF_wtA_le T j w
      have hA0 : 0 ≤ Formalism.MainNotions.WeightAlgebra.absA w := by
        rw [← h2]
        positivity
      rw [hpq] at hPl1
      have hℓ0 : 0 ≤ Real.log (max 1 ((D.R.r : ℝ) ^ Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w))) :=
        Real.log_nonneg (le_max_left _ _)
      have hℓexp : l1At σ P ≤ Real.exp (Real.log (max 1 ((D.R.r : ℝ) ^ Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w)))) := by
        rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
        dsimp only [l1At]
        exact le_trans (hPl1 σ) (le_max_right _ _)
      have hℓle : Real.log (max 1 ((D.R.r : ℝ) ^ Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w))) ≤
          (Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w) : ℝ) * D.R.r := by
        rcases Nat.eq_zero_or_pos D.R.r with h0 | h0
        · rw [h0, Nat.cast_zero, mul_zero, max_eq_left (pow_le_one₀ le_rfl zero_le_one), Real.log_one]
        · have h1 : (1 : ℝ) ≤ (D.R.r : ℝ) ^ Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w) := one_le_pow₀ (by exact_mod_cast h0)
          rw [max_eq_right h1, Real.log_pow]
          exact mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
      have hNs := GlobalTheory.T.log_supNorm_thetaGenerator_le hC D T h hG large₂ j hj w hP hL hr hlp (fun b => levRep (q b)) P hPh (f q) (hf q) σ _ hℓ0 hℓexp
      have hL0 : (0 : ℝ) ≤ large₂.sc.L := by linarith
      have hr0 : (0 : ℝ) ≤ D.R.r := Nat.cast_nonneg _
      have t1 : 0 ≤ 3 * (D.R.f : ℝ) * D.R.r * w.n * large₂.sc.L := mul_nonneg (by positivity) hL0
      have t2 : 0 ≤ 5 * Real.log (Module.finrank ℚ (recB h.toLawsCore).KO : ℝ) :=
        mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.2 Module.finrank_pos))
      have t3 : 0 ≤ Real.log |((NumberField.discr (recB h.toLawsCore).KO : ℤ) : ℝ)| /
          (Module.finrank ℚ (recB h.toLawsCore).KO : ℝ) := by
        apply div_nonneg _ (Nat.cast_nonneg _)
        apply Real.log_nonneg
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero _)
      rcases Nat.eq_zero_or_pos w.n with hn0 | hwn
      · have hr0' : D.R.r = 0 := by omega
        have hs1 : (D.R.sigW j).1 = 0 := by omega
        have hs2 : (D.R.sigW j).2 = 0 := by omega
        have hA : Formalism.MainNotions.WeightAlgebra.absA w = 0 := by
          have : IsEmpty (Fin (D.R.sigW j).1) := by rw [hs1]; infer_instance
          have : IsEmpty (Fin (D.R.sigW j).2) := by rw [hs2]; infer_instance
          simp [Formalism.MainNotions.WeightAlgebra.absA]
        have hZ0 : Zb D large₂ = 0 := by simp [Zb, hr0']
        have hrc : (D.R.r : ℝ) = 0 := by exact_mod_cast hr0'
        rw [hA, hrc] at hNs
        rw [hrc] at hℓle
        rw [hZ0]
        nlinarith
      · have h9430 := (GlobalTheory.T.supBounds_le_generatorConstant_mul_size D (recB h.toLawsCore) large₂ j w 0 hL hwn).1
        have hk1 : (Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w) : ℝ) * D.R.r ≤ 140 * D.R.r * large₂.sc.L * Formalism.MainNotions.WeightAlgebra.absA w := by
          have : (Formalism.L2.Pj.DF (T.Q.Dw j) (wtA w) : ℝ) * D.R.r ≤ Formalism.MainNotions.WeightAlgebra.absA w * D.R.r :=
            mul_le_mul_of_nonneg_right hDF hr0
          nlinarith [mul_nonneg hA0 hr0]
        linarith
