-- Prove2me | solution 1 for GlobalTheory.T.discreteSeries_KFinite_coeff_capelli_eigen_decay
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:29:10.202843+00:00
-- url     : https://prove2.me/submissions/4ed0f383-938f-4c52-ace6-5e162af470eb

import Mathlib
import Definitions.hex_08.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesKFiniteCoeffCapelliEigenDecay
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_04.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqUnitNormalizationLe
import Definitions.hex_3f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesKFiniteCoeffCapelliEigenDecayStatement
import Theorems.hex_3d.hex_5a.Thm_CompanionTheory_D_DSIC_discrete_series_infinitesimal_character
import Theorems.hex_01.hex_73.Thm_CompanionTheory_D_Upq_Sm_smooth_cyclic_vectors
import Theorems.hex_06.hex_3b.Thm_CompanionTheory_D_gk_admitted_k_finite_smooth
import Theorems.hex_71.hex_7d.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decay_infinite_range
import Theorems.hex_1d.hex_e2.Thm_CompanionTheory_FamilyDerivativeExpansion_DecS_decay_low_range
import Theorems.hex_55.hex_f5.Thm_CompanionTheory_PieriExpansion_Fd_harish_chandra_formal_degree
import Theorems.hex_ce.hex_ea.Thm_CompanionTheory_PieriExpansion_Fd_one_le_pOf
import Theorems.hex_55.hex_05.Thm_CompanionTheory_PieriExpansion_Fd_one_le_qOf
import Theorems.hex_32.hex_96.Thm_CompanionTheory_PieriExpansion_discrete_series_exist
import Theorems.hex_ae.hex_f9.Thm_CompanionTheory_PieriExpansion_infinitesimal_character_discrete_series
import Theorems.hex_0a.hex_fd.Thm_CompanionTheory_PieriExpansion_poulsen_discrete_series
import Theorems.hex_1a.hex_87.Thm_CompanionTheory_PieriExpansion_rank_one_pieri
import Theorems.hex_c3.hex_87.Thm_CompanionTheory_Zuck_zuckerman_gap
import Theorems.hex_67.hex_be.Thm_GlobalTheory_T_capelli_eigenvalue_kFinite_discreteSeries_coeff
import Theorems.hex_74.hex_34.Thm_GlobalTheory_T_centredCapelliOperator_forms_agree
import Theorems.hex_ae.hex_aa.Thm_GlobalTheory_isCoef_of_translate_smul_exists
import Theorems.hex_df.hex_9a.Thm_Gp91_GlobalTheory_T_smooth_and_inCC_of_isCoef_of_gap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open MeasureTheory Matrix Finset
noncomputable section
namespace CompanionTheory.PieriExpansion.Fd
open PI.UpqRep ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
theorem thrS_lt (ε : Fin n → Bool) (hn : 1 ≤ n) {h : ℝ} (hh : 43 * (n : ℝ) ^ 2 ≤ h) : G2.thrS ε + 1 < h := by
  have hq : S7.q0 ε ≤ n := (min_le_left _ _).trans ((Finset.card_filter_le _ _).trans (by simp))
  have hq' : (S7.q0 ε : ℝ) ≤ n := by exact_mod_cast hq
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (2 * (S7.q0 ε : ℝ)) ≤ 2 * n := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [(Nat.cast_nonneg (S7.q0 ε) : (0 : ℝ) ≤ _)]
  have h1 : (n : ℝ) * (S7.q0 ε : ℝ) ≤ n * n := mul_le_mul_of_nonneg_left hq' (by positivity)
  unfold G2.thrS
  rcases max_cases (2 * (n : ℝ)) (16 * (n : ℝ) * (S7.q0 ε : ℝ) + 8 * Real.sqrt (2 * (S7.q0 ε : ℝ))) with h2 | h2 <;>
    rw [h2.1] <;> nlinarith
end CompanionTheory.PieriExpansion.Fd
end
end
section
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
namespace CompanionTheory.PieriExpansion
theorem thrS_lt_of_gapOK {k r : ℕ} (ε : Fin (2 * r + k + 1) → Bool) {h : ℝ} (hok : GapOK k r h) :
    ReciprocityTheory.ChartRestriction.DS.G2.thrS ε + 1 < h :=
  Fd.thrS_lt ε (by omega) (by
    have h1 := hok.2.1
    have h2 : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ((2 * r + k + 1 : ℕ) : ℝ)), sq_nonneg ((2 * r + k + 1 : ℕ) : ℝ)])
end CompanionTheory.PieriExpansion
end
section
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
namespace CompanionTheory.PieriExpansion
theorem harish_chandra_formal_degree : HCFdegG := by
  rintro k r ε ⟨Q, hQ⟩
  by_cases hk : 1 ≤ k
  · obtain ⟨c, hc, h⟩ := Fd.harish_chandra_formal_degree _ ε (Fd.one_le_pOf hk hQ)
      (Fd.one_le_qOf hQ)
    refine ⟨c, hc, ?_⟩
    rintro lam H _ _ _ σ ⟨g, hg, hok⟩ hl hσ
    exact h lam H σ hl hσ g hg (thrS_lt_of_gapOK ε hok)
  · refine ⟨1, one_pos, ?_⟩
    rintro lam H _ _ _ σ ⟨g, -, hok⟩
    exact absurd hok.1 hk
end CompanionTheory.PieriExpansion
end
section
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory
namespace CompanionTheory.PieriExpansion
theorem hypsG_of_zuck (hZ : ZuckG) : HypsG :=
  ⟨⟨CompanionTheory.FamilyDerivativeExpansion.DecS.decay_low_range, CompanionTheory.FamilyDerivativeExpansion.DecS.decay_infinite_range, CompanionTheory.D.gk.admitted.k_finite_smooth, rank_one_pieri⟩,
    CompanionTheory.D.Upq.Sm.smooth_cyclic_vectors, infinitesimal_character_discrete_series, discrete_series_exist, hZ, poulsen_discrete_series, harish_chandra_formal_degree⟩
end CompanionTheory.PieriExpansion
end
section
open BranchingSupport BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.CoefRegG
theorem eigDec_of_isKFinCoefT : ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (f : B.Mat k r → (Wq →L[ℂ] Wp)), R.IsDS ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → (haveI := FiniteDimensional.complete ℂ Wp; PI.CapelliEig.IsKFinCoefT (k := k) (r := r) R.σ f) → EigDec f (aOf r h - 1) mu := by
  intro k r ε mu h R Wp Wq _ _ _ _ _ _ f hDS hgap hok hf
  have H : BranchingSupport.HypsG := CompanionTheory.PieriExpansion.hypsG_of_zuck CompanionTheory.Zuck.zuckerman_gap
  have := FiniteDimensional.complete ℂ Wp
  have := FiniteDimensional.complete ℂ Wq
  have hsm : PI.KFinSmooth := H.1.2.2.1
  have hDG : R.IsDG ε mu := ⟨hDS.1, hDS.2, h, hgap, hok⟩
  obtain ⟨s, hs⟩ := (GlobalTheory.isCoef_of_translate_smul_exists hsm k r ε mu R Wp Wq (fun _ => 0) (fun _ => 0) hDS).1 f hf
  obtain ⟨h1, h2⟩ := Gp91.GlobalTheory.T.smooth_and_inCC_of_isCoef_of_gap H k r ε mu h R Wp Wq (fun _ => 0) (fun _ => 0) f s hDG hgap hok hs
  refine ⟨h1, h2, fun y g hg => ?_⟩
  have hE := GlobalTheory.T.capelli_eigenvalue_kFinite_discreteSeries_coeff hsm CompanionTheory.D.DSIC.discrete_series_infinitesimal_character k r ε mu R.H R.σ Wp Wq hDS.1 hDS.2 f hf (y : ℂ) g hg
  rw [(GlobalTheory.T.centredCapelliOperator_forms_agree k r _ (y : ℂ) f).1, hE]
  simp only [Formalism.QuantumDeterminants.capP, Complex.ofReal_prod, Complex.ofReal_add]
end GlobalTheory.CoefRegG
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
open BranchingSupport BpJoin Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000
theorem solution : ∀ (k r : ℕ) (ε : Fin (2 * r + k + 1) → Bool) (mu : Fin (2 * r + k + 1) → ℝ) (h : ℝ) (R : Rep k r) (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (f : B.Mat k r → (Wq →L[ℂ] Wp)), R.IsDS ε mu → Formalism.QuantumDeterminants.GapAtLeast ε mu h → GapOK k r h → (haveI := FiniteDimensional.complete ℂ Wp; PI.CapelliEig.IsKFinCoefT (k := k) (r := r) R.σ f) → EigDec f (aOf r h - 1) mu := by
  first | exact @GlobalTheory.CoefRegG.eigDec_of_isKFinCoefT | exact GlobalTheory.CoefRegG.eigDec_of_isKFinCoefT | (intros; apply GlobalTheory.CoefRegG.eigDec_of_isKFinCoefT <;> assumption)
