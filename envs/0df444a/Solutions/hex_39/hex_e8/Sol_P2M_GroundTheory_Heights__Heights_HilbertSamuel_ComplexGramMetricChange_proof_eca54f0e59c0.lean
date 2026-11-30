-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_proof_eca54f0e59c0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:42:09.145399+00:00
-- url     : https://prove2.me/submissions/af55b62b-2f20-4956-8407-59e70a82fb82

import Mathlib
import Definitions.hex_f2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexGramMetricChange
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_2d.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionFormsIndependent
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_01.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexGramMetricChange
import Theorems.hex_6d.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_eval_smul_of_homog_c32d2adf116a
import Theorems.hex_ca.hex_01.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_resPt_ne_zero_9b220f3864e7
import Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_pair_smul_d5d3197efb78
import Theorems.hex_e5.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_continuous_diff_51ca3087a5e9
import Theorems.hex_c1.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_eventually_pow_le_7d197aa9fa05
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_24.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsSecBasis_card_eq
import Theorems.hex_22.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_eval_smul_of_homog
import Theorems.hex_13.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_isSecBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open ComplexGramMetricChange
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ComplexGramMetricChange
theorem _root_.solution (hMC : MetricChange.Statement) (hPB : ProjectionBounds.Statement)
    (hFS : PullFSExtension.Statement) (hPair : ResolutionMetricPair.Statement)
    (hInd : ResolutionFormsIndependent.Statement) (hDeg : ResolutionDegree.Statement) :
    ComplexGramMetricChange.Statement := by
  classical
  intro D Ω _ _ κ _ d m₁ P0₁ hs hc hle hp e he
  obtain ⟨A, L, W₀, W₁, dV, σ, -, hW₀, hW₁, hμ, hsec, hval, hdens⟩ := hPair D Ω κ d m₁ P0₁ hs hle hp
  choose c hc0 hσ hφ₀ hφ₁ using hval

  have hex : ∀ n, ∃ q : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis d.x n q.2 := fun n => by
    obtain ⟨b, hb⟩ := exists_isSecBasis d.x n
    exact ⟨⟨_, b⟩, hb⟩
  let p : ℕ → (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ) := fun n => (hex n).choose
  have hp' : ∀ n, IsSecBasis d.x n (p n).2 := fun n => (hex n).choose_spec
  have hhom : ∀ n k, ((p n).2 k).IsHomogeneous n := fun n k => by
    obtain ⟨f, hf, hfe⟩ := (hp' n).1 k
    rw [hfe]
    exact hf.map _
  let v : ∀ n, Fin (p n).1 → Fin A.n → d.R.X → ℂ := fun n k => σ n ((p n).2 k)
  have hli : ∀ n, LinearIndependent ℂ (v n) := by
    intro n
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g = 0 := hInd D Ω κ d n _ (p n).2 (hp' n) g fun y => by
      have h := congrFun (congrFun hg (chartIdx A y)) y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
        hσ y n _ (hhom n _), eval_smul_of_homog ((hhom n _).map _)] at h
      have hcn : c y ^ n ≠ 0 := pow_ne_zero _ (hc0 y)
      apply (mul_right_inj' hcn).1
      rw [mul_zero, Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    intro k
    rw [h0]
    rfl
  let V : ℕ → Submodule ℂ (Fin A.n → d.R.X → ℂ) := fun n => Submodule.span ℂ (Set.range (v n))
  have : ∀ n, FiniteDimensional ℂ (V n) := fun n => FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hrank : ∀ n, Module.finrank ℂ (V n) = (p n).1 := fun n =>
    (finrank_span_eq_card (hli n)).trans (Fintype.card_fin _)
  let eB : ∀ n, Module.Basis (Fin (Module.finrank ℂ (V n))) ℂ (V n) := fun n =>
    (Module.Basis.span (hli n)).reindex (finCongr (hrank n).symm)

  have hgram : ∀ (W : Weight L) (m : ConeMetric ℂ (Ix κ)),
      (∀ y, W.φ (chartIdx A y) y = 2 * Real.log (m.ρ (c y • resPt d y))) → ∀ n,
      chiGram W dV n (fun a => ((eB n a : V n) : Fin A.n → d.R.X → ℂ)) =
        -(1 / 2) * Real.log (Matrix.det (fun k l => ∫ y, pairVal m n ((p n).2 k) ((p n).2 l) (resPt d y) ∂d.dV :
          Matrix (Fin (p n).1) (Fin (p n).1) ℂ)).re := by
    intro W m hW n
    have he : (fun a => ((eB n a : V n) : Fin A.n → d.R.X → ℂ)) = fun a => v n ((finCongr (hrank n).symm).symm a) := by
      funext a
      simp only [eB, Module.Basis.reindex_apply, Module.Basis.span_apply]
    have hsub : gram W dV n (fun a => v n ((finCongr (hrank n).symm).symm a)) =
        (gram W dV n (v n)).submatrix (finCongr (hrank n).symm).symm (finCongr (hrank n).symm).symm := by
      ext a a'
      rfl
    have hg : gram W dV n (v n) = fun k l => ∫ y, pairVal m n ((p n).2 k) ((p n).2 l) (resPt d y) ∂d.dV := by
      ext k l
      simp only [gram, Matrix.of_apply, hμ, v]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [hσ y n _ (hhom n k), hσ y n _ (hhom n l), hW y]
      exact pair_smul m (resPt_ne_zero d y) (hc0 y) (hhom n k) (hhom n l)
    rw [chiGram, he, hsub, Matrix.det_submatrix_equiv_self, hg]
  have hC₀ : ∀ n, resCChi d n = -(1 / 2) * Real.log (Matrix.det (fun k l =>
      ∫ y, pairVal d.m n ((p n).2 k) ((p n).2 l) (resPt d y) ∂d.dV :
        Matrix (Fin (p n).1) (Fin (p n).1) ℂ)).re := fun n => by
    rw [resCChi, dif_pos (hex n)]
    rfl
  have hC₁ : ∀ n, resCChi (d.withMetric m₁ P0₁ hs hc hle hp) n = -(1 / 2) * Real.log (Matrix.det (fun k l =>
      ∫ y, pairVal m₁ n ((p n).2 k) ((p n).2 l) (resPt d y) ∂d.dV :
        Matrix (Fin (p n).1) (Fin (p n).1) ℂ)).re := fun n => by
    rw [resCChi, dif_pos (show ∃ q : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ),
      IsSecBasis (d.withMetric m₁ P0₁ hs hc hle hp).x n q.2 from hex n)]
    rfl

  obtain ⟨mF, hsF, hcF, hpF, hpullF⟩ := hFS D Ω κ d.x e he
  obtain ⟨-, -, C, -, -, -, -, hr, -⟩ := hPB D Ω κ (d.withMetric mF ⊥ hsF hcF bot_le hpF) e he hpullF
  have hr' : ∀ n : ℕ, |(Module.finrank ℤ (sec ℤ d.x n) : ℝ) - (projDeg d.x e : ℝ) * (n : ℝ) ^ D /
      (D.factorial : ℝ)| ≤ C * ((n : ℝ) + 1) ^ (D - 1) := hr
  have hsmooth : ∀ t : ℝ, IsSmoothMetric (interp d.m m₁ t) := fun t => by
    show ContDiffOn ℝ _ (fun z => d.m.ρ z ^ (1 - t) * m₁.ρ z ^ t) _
    exact (d.smooth.rpow_const_of_ne fun z hz => (d.m.pos z hz).ne').mul
      (hs.rpow_const_of_ne fun z hz => (m₁.pos z hz).ne')
  have hInt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ y, bergmanDens (W₀.lerp W₁ t) dV y ∂dV.μ = (projDeg d.x e : ℝ) / (D.factorial : ℝ) := by
    intro t ht
    have h := hdens t ht (fun _ => 1) continuous_const
    simp only [one_mul] at h
    rw [h, hDeg D Ω κ d e _ he (hsmooth t)]
  have hdim : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∫ y, bergmanDens (W₀.lerp W₁ t) dV y ∂dV.μ - ε) * (n : ℝ) ^ D ≤ Module.finrank ℂ (V n) := by
    intro t ht ε hε
    rw [hInt t ht]
    filter_upwards [eventually_pow_le C ε hε d.one_le] with n hn
    rw [hrank n, (hp' n).card_eq]
    have h := (abs_le.1 (hr' n)).1
    have e1 : ((projDeg d.x e : ℝ) / (D.factorial : ℝ) - ε) * (n : ℝ) ^ D =
        (projDeg d.x e : ℝ) * (n : ℝ) ^ D / (D.factorial : ℝ) - ε * (n : ℝ) ^ D := by ring
    rw [e1]
    linarith
  have hVle : ∀ n, V n ≤ L.sections n := fun n =>
    Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hsec n _ (hhom n k))
  have hM := hMC A L W₀ W₁ dV hW₀ hW₁ V hVle hdim eB

  have hdiff : ∀ y, Weight.diff W₁ W₀ y = 2 * logRatio d.m m₁ (resPt d y) := by
    intro y
    have hz := resPt_ne_zero d y
    have hcn : ‖c y‖ ≠ 0 := norm_ne_zero_iff.2 (hc0 y)
    rw [Weight.diff, hφ₁ y, hφ₀ y, logRatio, m₁.smul, d.m.smul, Real.log_mul hcn (m₁.pos _ hz).ne',
      Real.log_mul hcn (d.m.pos _ hz).ne', Real.log_div (m₁.pos _ hz).ne' (d.m.pos _ hz).ne']
    ring
  have hcont : Continuous fun y => logRatio d.m m₁ (resPt d y) := by
    have h : (fun y => logRatio d.m m₁ (resPt d y)) = fun y => Weight.diff W₁ W₀ y / 2 := by
      funext y
      rw [hdiff]
      ring
    rw [h]
    exact (continuous_diff W₁ W₀).div_const 2
  have hK : ∫ t in (0 : ℝ)..1, ∫ y, Weight.diff W₁ W₀ y * bergmanDens (W₀.lerp W₁ t) dV y ∂dV.μ =
      2 / (D.factorial : ℝ) * resMetricInt d m₁ := by
    rw [resMetricInt, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    simp only [hdiff]
    have h := hdens t ht _ hcont
    simp only [mul_assoc]
    rw [integral_const_mul, h]
    ring

  rw [isLittleO_iff]
  intro ε hε
  filter_upwards [hM ε hε] with n hn
  rw [hgram W₁ m₁ hφ₁ n, hgram W₀ d.m hφ₀ n, hK] at hn
  rw [hC₁ n, hC₀ n, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (D + 1))]
  have e2 : (n : ℝ) ^ (D + 1) / 2 * (2 / (D.factorial : ℝ) * resMetricInt d m₁) =
      (n : ℝ) ^ (D + 1) / (D.factorial : ℝ) * resMetricInt d m₁ := by ring
  rw [e2] at hn
  exact hn
end ComplexGramMetricChange
end GroundTheory.Heights₂.Heights.HilbertSamuel
