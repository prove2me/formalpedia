-- Prove2me | solution 1 for P2M_CompanionTheory_D_gk_FinalFormK_dense_sm__8c1d2c0df7e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:07:43.870864+00:00
-- url     : https://prove2.me/submissions/0319d604-f9da-409b-9eaa-bf6d4aed2adb

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_b3.hex_05.Thm_CompanionTheory_D_Upq_Sm_IsSm_add
import Theorems.hex_89.hex_08.Thm_CompanionTheory_D_Upq_Sm_IsSm_smul
import Theorems.hex_ee.hex_b4.Thm_CompanionTheory_D_Upq_Sm_IsSm_zero
import Theorems.hex_9b.hex_f4.Thm_CompanionTheory_D_Upq_Sm_SmOn_add
import Theorems.hex_ef.hex_a9.Thm_CompanionTheory_D_Upq_Sm_apply_integral
import Theorems.hex_66.hex_34.Thm_CompanionTheory_D_Upq_Sm_isCompact_supp
import Theorems.hex_7d.hex_d1.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_add
import Theorems.hex_f7.hex_ae.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_smul
import Theorems.hex_96.hex_ab.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_zero
import Theorems.hex_4e.hex_44.Thm_CompanionTheory_D_gk_Poul_IsBump_cpt
import Theorems.hex_cc.hex_91.Thm_CompanionTheory_D_gk_Poul_IsSmForm_continuous
import Theorems.hex_14.hex_ad.Thm_CompanionTheory_D_gk_Poul_exists_isBump
import Theorems.hex_e9.hex_0b.Thm_CompanionTheory_D_gk_Poul_isSm_avg
import Theorems.hex_60.hex_ca.Thm_CompanionTheory_D_gk_admitted_Gard_eq_zero_of_alt_alt
import Theorems.hex_9b.hex_2e.Thm_CompanionTheory_D_gk_admitted_Gard_exists_nhds_close
import Theorems.hex_1c.hex_4a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_avg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution {n : ℕ} {G : Set (Mat n)} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {σ : Mat n → (H →L[ℂ] H)} (hG : IsMatGroup G) (θ : Mat n →L[ℝ] Mat n)
    (hθ : ∀ x ∈ G, θ x = x⁻¹) (hσ : RepOn G σ) (hc : ∀ v, ContinuousOn (fun g => σ g v) G) :
    Dense {v | IsSm G σ v} := by
  let S : Submodule ℂ H :=
    { carrier := {x | IsSm G σ x}
      add_mem' := fun ha hb => ha.add hb
      zero_mem' := IsSm.zero
      smul_mem' := fun c _ hx => hx.smul c }
  change Dense (S : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro z hz
  have hρ : ∀ u, Continuous fun x : MG G hG => σ x.mat u := fun u =>
    (hc u).comp_continuous MG.continuous_mat fun g => g.mem
  obtain ⟨V, hV, hclose⟩ := admitted.Gard.exists_nhds_close (fun x : MG G hG => σ x.mat) hρ
    (fun u => by show σ 1 u = u; rw [hσ.map_one]; rfl) (Submodule.span ℂ {z})
  obtain ⟨φ, hφ, hφV⟩ := exists_isBump hG θ hθ hV
  let Q : H →L[ℂ] H := Sᗮ.starProjection
  have hQ : Q (avg hG φ σ z) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 (S.le_orthogonal_orthogonal (isSm_avg hσ hc hφ z))
  have hQz : Q z = z := Submodule.starProjection_eq_self_iff.2 hz
  refine admitted.Gard.eq_zero_of_alt_alt (haar : Measure (MG G hG)) (fun x : MG G hG => Q ∘L σ x.mat)
    (fun u => Q.continuous.comp (hρ u)) (hφ.smooth.continuous.comp MG.continuous_mat)
    (HasCompactSupport.intro (isCompact_supp hφ.cpt) fun x hx => image_eq_zero_of_notMem_tsupport (f := φ) hx)
    (fun x => hφ.nonneg _) hφ.one z (fun x hx => ?_) ?_
  · have h1 := hclose x (hφV x hx) z (Submodule.mem_span_singleton_self z)
    refine le_trans ?_ h1
    conv_lhs => rw [← hQz]
    show ‖Q (σ x.mat (Q z)) - Q z‖ ≤ _
    rw [← map_sub, hQz]
    exact Sᗮ.norm_starProjection_apply_le _
  · rw [← hQ, avg, apply_integral Q hφ.smooth.continuous hφ.cpt (hρ z)]
    rfl
end CompanionTheory.D.gk.FinalFormK
