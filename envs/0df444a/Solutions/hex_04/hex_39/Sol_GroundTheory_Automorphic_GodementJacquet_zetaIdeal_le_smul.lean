-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.zetaIdeal_le_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:32.530323+00:00
-- url     : https://prove2.me/submissions/85eda8f5-c66a-433a-847a-eb4d4e41fa54

import Mathlib
import Definitions.hex_db.hex_ae.Def_GroundTheory_AutomorphicForms_GL2_GJLaurentIdeal
import Definitions.hex_34.hex_fb.Def_GroundTheory_AutomorphicForms_GL2_GJZetaCore
import Definitions.hex_12.hex_1f.Def_GroundTheory_AutomorphicForms_GL2_GJLocalZeta
import Theorems.hex_ef.hex_34.Thm_GroundTheory_Automorphic_GodementJacquet_exists_eval_mul
import Theorems.hex_6a.hex_54.Thm_GroundTheory_Automorphic_GodementJacquet_exists_re_of_norm_qs_lt
import Theorems.hex_11.hex_78.Thm_GroundTheory_Automorphic_GodementJacquet_qs_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
variable {π : Representation ℂ (GL (Fin n) F) V}
omit [BorelSpace (GL (Fin n) F)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ : Measure (GL (Fin n) F)) {c : NNReal} (hc : c ≠ 0) :
    zetaIdeal π μ ≤ zetaIdeal π (c • μ) := by
  refine Submodule.span_le.2 fun R hR => ?_
  obtain ⟨Φ, v, ℓ, hΦ, hℓ, s₀, hZ⟩ := hR
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have hmem : RatFunc.C ((c : ℝ) : ℂ) * R ∈ zetaSet π (c • μ) := by
    obtain ⟨ε, hε, hεR⟩ := exists_eval_mul (RatFunc.C ((c : ℝ) : ℂ)) R
    obtain ⟨s₁, hs₁⟩ := exists_re_of_norm_qs_lt (F := F) hε
    refine ⟨Φ, v, ℓ, hΦ, hℓ, max s₀ s₁, fun s hs => ?_⟩
    rw [hεR _ (qs_ne_zero s) (hs₁ s ((le_max_right _ _).trans_lt hs)), RatFunc.eval_C,
      ← hZ s ((le_max_left _ _).trans_lt hs), zetaIntegral, zetaIntegral,
      integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    rfl
  have h : R = ((c : ℝ) : ℂ)⁻¹ • (RatFunc.C ((c : ℝ) : ℂ) * R) := by
    rw [Algebra.smul_def, RatFunc.algebraMap_eq_C, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc',
      map_one, one_mul]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end GroundTheory.Automorphic.GodementJacquet
