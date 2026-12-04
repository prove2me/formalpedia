-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.harishChandra_regularity_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:36:40.520157+00:00
-- url     : https://prove2.me/submissions/a35ff92f-0a02-46db-823d-490f9aaa0a00

import Mathlib
import Definitions.hex_b9.hex_31.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ContDiffCompCoordEquiv
import Definitions.hex_30.hex_91.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpChart
import Definitions.hex_26.hex_af.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_ExpHaar
import Definitions.hex_61.hex_ff.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_TupleOp
import Definitions.hex_1d.hex_0f.Def_GroundTheory_AutomorphicForms_GKModules_Casimir
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Definitions.hex_df.hex_1b.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticParametrix
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Theorems.hex_42.hex_9e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_analyticAt_of_aeval_laplacian_eq_zero
import Theorems.hex_c0.hex_30.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_eq_conv_of_aeval_laplacian_eq_zero
import Theorems.hex_76.hex_eb.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_aeval_laplacian_eq_zero
import Theorems.hex_b2.hex_f7.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_cartanData_complex
import Theorems.hex_ca.hex_c1.Thm_GroundTheory_Automorphic_traceForm_lie
import Theorems.hex_20.hex_65.Thm_GroundTheory_Automorphic_traceForm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Sobolev Set Filter Topology MeasureTheory
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open Matrix
open scoped Matrix.Norms.L2Operator
open GroundTheory.Automorphic.IsExpLieAlgebra
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Subgroup (Matrix ι ι ℂ)ˣ} {𝔤 : Submodule ℝ (Matrix ι ι ℂ)} (h : IsExpLieAlgebra G 𝔤)
    (hstar : ∀ X ∈ 𝔤, Xᴴ ∈ 𝔤) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {f : G → ℂ} (hf : h.IsSmoothFun f) (hK : IsRightKFinite (maxCompact G) f)
    (hZ : h.IsZFinite ⟨f, hf⟩) :
    (∀ g : G, AnalyticAt ℝ (fun Y : 𝔤 => f (g * h.expG Y)) 0) ∧
    ∀ U ∈ 𝓝 (1 : G), ∃ α : G → ℂ, (letI := h.chartedSpace; ContMDiff 𝓘(ℝ, 𝔤) 𝓘(ℝ, ℂ) ∞ α) ∧
      HasCompactSupport α ∧ tsupport α ⊆ U ∧ ∀ g : G, f g = ∫ y, f (g * y⁻¹) * α y ∂μ := by
  obtain ⟨d, b, ε, hε, horth, hKb⟩ := h.exists_cartanData_complex hstar
  obtain ⟨P, hPm, hPd, hPf⟩ := h.exists_aeval_laplacian_eq_zero (maxCompact G)
    (traceForm h.lieSubalgebra) b ε hε horth (fun X Y => traceForm_symm X Y)
    (fun X Y Z => traceForm_lie X Y Z) hKb ⟨f, hf⟩ hK hZ
  exact ⟨fun g => h.analyticAt_of_aeval_laplacian_eq_zero b P hPm ⟨f, hf⟩ hPf g, fun U hU =>
    h.exists_eq_conv_of_aeval_laplacian_eq_zero μ b P hPm hPd ⟨f, hf⟩ hPf hU⟩
end GroundTheory.Automorphic.IsExpLieAlgebra
