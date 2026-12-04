-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx2.topLiftVanishing_of_density_of_radialOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:39:11.201666+00:00
-- url     : https://prove2.me/submissions/6e1809e7-9620-46e5-9072-301fd41ce4a5

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_1e.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VanishingAtRelevantPoints
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_5f.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetClassEstimate
import Definitions.hex_e5.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FibreExpansionZeroFails
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_d9.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseCutoffIsTruncation
import Theorems.hex_5a.hex_c2.Thm_Formalism_FourierDecayAlt_P_Topx2_orbConv_common
import Theorems.hex_b0.hex_a3.Thm_Formalism_FourierDecayAlt_P_Topx2_inCC_le
import Theorems.hex_10.hex_cc.Thm_Formalism_FourierDecayAlt_P_Topx2_base_cutoff_is_truncation
import Theorems.hex_7c.hex_9d.Thm_Formalism_FourierDecayAlt_P_Topx2_opApply_diffOp
import Theorems.hex_a7.hex_28.Thm_Formalism_FourierDecayAlt_P_Topx2_opOrder_diffOp
import Theorems.hex_a6.hex_b9.Thm_Formalism_FourierDecayAlt_P_Topx2_rho_sub
import Theorems.hex_68.hex_d1.Thm_Formalism_FourierDecayAlt_P_Topx2_inDDPlus_diff
import Theorems.hex_20.hex_84.Thm_Formalism_FourierDecayAlt_P_Topx2_thr_arith
import Theorems.hex_85.hex_0d.Thm_Formalism_FourierDecayAlt_P_Topx2_cutAll_empty
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_01.hex_9f.Thm_Formalism_FourierDecayAlt_P_B2x9_swap
import Theorems.hex_67.hex_8c.Thm_Formalism_FourierDecayAlt_P_B5_ae_inSS
import Theorems.hex_70.hex_2a.Thm_Formalism_FourierDecayAlt_P_B6_ae_inSS
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_B7_ae_inSS
import Theorems.hex_1c.hex_52.Thm_Formalism_FourierDecayAlt_P_B7_sgs_mem
import Theorems.hex_62.hex_9d.Thm_Formalism_FourierDecayAlt_P_Dx2_OrbJ_ae_inSS
import Theorems.hex_fc.hex_eb.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_gf_sgs
import Theorems.hex_8a.hex_6d.Thm_Formalism_FourierDecayAlt_P_JCx1_needs_orbJ_smul_of_ae
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_f1.hex_92.Thm_Formalism_FourierDecayAlt_P_budget_class_estimate
import Theorems.hex_2b.hex_28.Thm_Formalism_FourierDecayAlt_P_c6_budgetArith_proof
import Theorems.hex_86.hex_da.Thm_Formalism_FourierDecayAlt_P_orbital_data_of_parts
import Theorems.hex_c1.hex_9b.Thm_Formalism_FourierDecayAlt_P_orbital_integral_commutes_large
import Theorems.hex_3e.hex_cc.Thm_Formalism_FourierDecayAlt_P_orbital_integral_indep_choice
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_49.hex_8e.Thm_Formalism_FourierDecayAlt_P_radial_measure_is_haar
import Theorems.hex_6d.hex_73.Thm_Formalism_FourierDecayAlt_P_relevant_points_holds
import Theorems.hex_cf.hex_27.Thm_Formalism_FourierDecayAlt_P_vanishing_at_relevant_points
import Theorems.hex_5e.hex_cf.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_ptMatN_monoP__b18c13a6c4a0
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Topx2
theorem _root_.solution (hDens : C6.LemmaDens) (hRad : LiftRadialOp) : Top.TopLiftVanishing := by
  intro Cb hCb
  obtain ⟨C₀v, hC₀v⟩ := Formalism.FourierDecayAlt.P.vanishing_at_relevant_points Formalism.FourierDecayAlt.P.orbital_integral_commutes_large hDens Cb hCb
  obtain ⟨c₃, hc₃, hConv⟩ := orbConv_common
  obtain ⟨C₀b, hC₀b⟩ := Formalism.FourierDecayAlt.P.c6_budgetArith_proof Cb (⌈8 * c₃⌉₊ + 1) hCb
  refine ⟨max C₀v C₀b, ?_⟩
  intro Wp Wq _ _ _ _ _ _ P Bs ν' m₀ L st Θ Θ' hr hpl _hbf hT hT' hD hD' w As A ε F h1 h2 _hAu hA hcl e p _hp
  obtain ⟨nf, fib, o, κ, Dop, hfib, hDD, ho, hκ, hΘ⟩ := hD w e
  obtain ⟨nf', fib', o', κ', Dop', hfib', hDD', ho', hκ', hΘ'⟩ := hD' w e
  obtain ⟨hε, -, hclm, hsupp⟩ := hcl
  have hrr : (1 : ℝ) ≤ P.r := by exact_mod_cast hr
  have hAs0 : (0 : ℝ) ≤ As := Nat.cast_nonneg _
  have hr4 : (0 : ℝ) ≤ ((P.r : ℝ) + 1) ^ 4 := by positivity
  have hAv : C₀v * ((P.r : ℝ) + 1) ^ 4 * (As : ℝ) ≤ A :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr4) hAs0) hA
  have hAb : C₀b * ((P.r : ℝ) + 1) ^ 4 * (As : ℝ) ≤ A :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hr4) hAs0) hA
  have hn2 : 2 * P.r + 2 ≤ 2 * P.r + P.k + 1 := by have := Bs.k_pos; omega
  have hn1 : (1 : ℝ) ≤ ((2 * P.r + P.k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * P.r + P.k + 1)
  have hCV : 8 * c₃ ≤ ((⌈8 * c₃⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (8 * c₃); push_cast; linarith

  have hdecay : ∀ (nf₁ : ℕ) (fib₁ : Fin nf₁ → B.Mat P.k P.r → C6.EndH Wp Wq) (o₁ κ₁ : ℕ)
      (Dop₁ : B.DiffOp P.k P.r Wp Wq), (∀ j, C6.FibBound Bs (fib₁ j)) → C6.InDDPlus Bs fib₁ ∅ o₁ κ₁ Dop₁ →
      (o₁ : ℝ) ≤ Cb * (w.length : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) →
      (κ₁ : ℝ) ≤ Cb * ((P.r : ℝ) + 1) * (o₁ : ℝ) →
      B.InCC (c₃ * ((P.r : ℝ) + 1) ^ 2 * ((P.r : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) + 1)) 1 (B.opApply Dop₁ F) := by
    intro nf₁ fib₁ o₁ κ₁ Dop₁ hf₁ hd₁ ho₁ hκ₁
    have hB := Formalism.FourierDecayAlt.P.budget_class_estimate P.k P.r Wp Wq Bs nf₁ fib₁ ∅ o₁ κ₁ Dop₁ ε 1 chi0 A F hε one_pos
      base_cutoff_is_truncation hf₁ hd₁ hclm hsupp 1
    rw [cutAll_empty] at hB
    refine inCC_le ?_ hB
    have hBA := hC₀b P.r (2 * P.r + P.k + 1) w.length o₁ κ₁ As A hr hn2 h1 h2 ho₁ hκ₁ hAb
    have hthr := thr_arith hc₃ hCV hrr hn1
    have hmm : (1 : ℝ) ≤ (C6.mmV (⌈8 * c₃⌉₊ + 1) P.r : ℝ) := by
      unfold C6.mmV
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hkey : 3 * ((P.r : ℝ) + 1) * (((1 : ℕ) : ℝ) + o₁) ≤
        3 * ((P.r : ℝ) + 1) * ((C6.mmV (⌈8 * c₃⌉₊ + 1) P.r : ℝ) + o₁) :=
      mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
    unfold C6.AV at hBA
    push_cast at hBA hthr hkey ⊢
    linarith

  unfold D.vecV
  by_cases h : D.IsLocPt p (P.r + 1) ∧ 0 < D.ptG (Tz P.k P.r Bs.z * Tz P.k P.r Bs.z') P.r p
  swap
  · rw [dif_neg h, dif_neg h]
  rw [dif_pos h, dif_pos h]
  by_cases h' : ∃ γ ∈ B.GV P.k P.r, Zhat P.k P.r Bs.z Bs.z' γ = D.ptMatN p (P.r + 1) ∧ D.IsDFrame Bs ν' m₀ γ
  swap
  · rw [dif_neg h', dif_neg h']
  rw [dif_pos h', dif_pos h']
  obtain ⟨hγ, hZ, -⟩ := h'.choose_spec
  obtain ⟨hmono, hd⟩ := Formalism.FourierDecayAlt.P.Dx2.VV.ptMatN_monoP' p (P.r + 1) h.1.2 h.1.1
  have hZm := hZ.trans hmono
  have hrel : C6.IsRelevant Bs h'.choose := Formalism.FourierDecayAlt.P.relevant_points_holds P.k P.r Wp Wq Bs p h'.choose h.1 hγ hZ
  have hGpos : 0 < Gf P.k P.r Bs.z Bs.z' h'.choose := by
    rw [← Formalism.FourierDecayAlt.P.ptG_spec P.k P.r Bs.z Bs.z' p h'.choose h.1 hZ]; exact h.2
  obtain ⟨O, hOμ, hOJ⟩ := Formalism.FourierDecayAlt.P.orbital_data_of_parts Formalism.FourierDecayAlt.P.radial_measure_is_haar Formalism.FourierDecayAlt.P.orbital_integral_indep_choice P.k P.r Wp Wq Bs
    h'.choose _ _ hrel hd hZm
  obtain ⟨θ, hθ, hθint⟩ := hConv P.k P.r Wp Wq Bs h'.choose _ _ _ hγ hd hZm hGpos le_rfl

  have horb : ∀ (G₁ G₂ : B.Mat P.k P.r → (Wq →L[ℂ] Wp)), (∀ g ∈ C6.domL Bs ∅, G₁ g = G₂ g) →
      ∀ᵐ q ∂Bs.μSS, D.orbIntegrand Bs h'.choose G₁ q = (1 : ℂ) • D.orbIntegrand Bs h'.choose G₂ q := by
    intro G₁ G₂ hG
    filter_upwards [Formalism.FourierDecayAlt.P.B5.ae_inSS Bs] with q hq
    have hm : B.sgs q h'.choose ∈ C6.domL Bs ∅ :=
      ⟨Formalism.FourierDecayAlt.P.B7.sgs_mem Bs hq hγ, by rw [Formalism.FourierDecayAlt.P.JCx1.needs.gf_sgs Bs hq]; exact hGpos, by simp⟩
    simp only [D.orbIntegrand, B.rho, hG _ hm, one_smul]
  rw [Formalism.FourierDecayAlt.P.JCx1.needs.orbJ_smul_of_ae Bs h'.choose _ _ _ 1 (horb _ _ (hΘ F)),
    Formalism.FourierDecayAlt.P.JCx1.needs.orbJ_smul_of_ae Bs h'.choose _ _ _ 1 (horb _ _ (hΘ' F)), one_smul, one_smul]
  have hi₁ := hθint _ (hdecay _ fib _ _ Dop hfib hDD ho hκ)
  have hi₂ := hθint _ (hdecay _ fib' _ _ Dop' hfib' hDD' ho' hκ')
  have hθO : D.IsNormCut Bs h'.choose O.μR θ := by rw [hOμ]; exact hθ
  rw [← hOJ _ ⟨θ, hθO, hi₁⟩, ← hOJ _ ⟨θ, hθO, hi₂⟩]
  have hw₁ := O.weil (B.opApply Dop F) θ hθO.1 hθO.2.1 hθO.2.2 hi₁
  have hw₂ := O.weil (B.opApply Dop' F) θ hθO.1 hθO.2.1 hθO.2.2 hi₂

  have hΔ := inDDPlus_diff Bs hDD hDD'
  have hRZ : C6.RadZero Bs (diffOp Dop Dop') := by
    intro J hJ hE g hg
    rw [opApply_diffOp, sub_eq_zero]
    exact hRad Wp Wq P Bs L st Θ Θ' hr hpl hT hT' w e Dop Dop' hDD.1 hDD.2.1 hDD'.1 hDD'.2.1 hΘ hΘ' J
      (by rw [← opOrder_diffOp]; exact hJ) hE g hg
  have hfibA : ∀ j, C6.FibBound Bs (Fin.append fib fib' j) := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact hfib i
    · rw [Fin.append_right]; exact hfib' i
  have hoΔ : ((max o o' : ℕ) : ℝ) ≤ Cb * (w.length : ℝ) * ((2 * P.r + P.k + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_max]; exact max_le ho ho'
  have hκΔ : ((max κ κ' : ℕ) : ℝ) ≤ Cb * ((P.r : ℝ) + 1) * ((max o o' : ℕ) : ℝ) := by
    rw [Nat.cast_max, Nat.cast_max]
    have hc0 : 0 ≤ Cb * ((P.r : ℝ) + 1) := by positivity
    exact max_le (le_trans hκ (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0))
      (le_trans hκ' (mul_le_mul_of_nonneg_left (le_max_right _ _) hc0))
  have hV := hC₀v P.k P.r Wp Wq Bs (nf + nf') (Fin.append fib fib') ∅ (max o o') (max κ κ') w.length As
    (diffOp Dop Dop') ε 1 chi0 A F h'.choose O hr hε one_pos base_cutoff_is_truncation hfibA hΔ hRZ hoΔ hκΔ h1 h2 hAv hclm
    hsupp hrel hGpos
  rw [cutAll_empty] at hV
  have e3 : B.opApply (diffOp Dop Dop') F = fun x => B.opApply Dop F x - B.opApply Dop' F x :=
    funext fun x => opApply_diffOp Dop Dop' F x
  have hsplit : (fun q => θ q • D.orbIntegrand Bs h'.choose (B.opApply (diffOp Dop Dop') F) q) =
      fun q => θ q • D.orbIntegrand Bs h'.choose (B.opApply Dop F) q -
        θ q • D.orbIntegrand Bs h'.choose (B.opApply Dop' F) q := by
    funext q
    simp only [D.orbIntegrand, e3, rho_sub, smul_sub]
  have hi₃ : Integrable (fun q => θ q • D.orbIntegrand Bs h'.choose (B.opApply (diffOp Dop Dop') F) q)
      Bs.μSS := by
    rw [hsplit]; exact hi₁.sub hi₂
  have hw₃ := O.weil (B.opApply (diffOp Dop Dop') F) θ hθO.1 hθO.2.1 hθO.2.2 hi₃
  rw [hV] at hw₃
  change ∫ q, θ q • D.orbIntegrand Bs h'.choose (B.opApply (diffOp Dop Dop') F) q ∂Bs.μSS = 0 at hw₃
  rw [hsplit, integral_sub hi₁ hi₂, sub_eq_zero] at hw₃
  rw [← hw₁, ← hw₂]
  exact hw₃
end Formalism.FourierDecayAlt.P.Topx2
