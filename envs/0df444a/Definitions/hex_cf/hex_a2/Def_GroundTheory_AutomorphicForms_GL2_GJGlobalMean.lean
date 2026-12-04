-- Prove2me | Definitions.hex_cf.hex_a2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalMean
-- name    : GroundTheory_AutomorphicForms_GL2_GJGlobalMean
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:17:18.38806+00:00
-- url     : https://prove2.me/theorems/cfa2aad1-5a8a-5548-bba2-953e2159211e
-- title:
--   GJGlobal Mean
-- statement:
--   Definitions and structural lemmas for GJGlobal Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalMean.lean

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_e0.hex_d7.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
import Theorems.hex_14.hex_da.Thm_GroundTheory_Global_IdeleClassGroup_mk_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField ComplexConjugate
open scoped NumberField.AdeleRing InnerProductSpace ENNReal
namespace GroundTheory.Automorphic
noncomputable section
namespace GJGlobal
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
theorem memLp_cuspQuot_of_bounded {ψ : AdelicGLn.AdelicGL K n → ℂ} (hψc : Continuous ψ)
    (hψl : IsLeftInvariant ψ) (hbd : ∃ C, ∀ g ∈ normOneGL K n, ‖ψ g‖ ≤ C) :
    MemLp (cuspQuot hψl) 2 (quotientMeasure Γ₁ μ) := by
  have := Reduction.isFiniteMeasure_quotientMeasure (K := K) (n := n) μ
  obtain ⟨C, hC⟩ := hbd
  refine MemLp.of_bound (continuous_cuspQuot _ hψc).aestronglyMeasurable C
    (Eventually.of_forall fun q => ?_)
  obtain ⟨y, rfl⟩ := mk_surjective Γ₁ q
  exact hC y y.2
end GJGlobal
end
end GroundTheory.Automorphic


