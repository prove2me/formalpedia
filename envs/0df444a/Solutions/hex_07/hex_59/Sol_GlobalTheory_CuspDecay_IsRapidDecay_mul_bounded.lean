-- Prove2me | solution 1 for GlobalTheory.CuspDecay.IsRapidDecay.mul_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:49:17.704295+00:00
-- url     : https://prove2.me/submissions/095c871b-c609-4cf6-b9f3-f9623d270e25

import Mathlib
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WordDerivatives
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_c0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmDataIsCMExtAndGramIsHermND
import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Theorems.hex_c4.hex_a9.Thm_GlobalTheory_CuspDecay_exists_height_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies MeasureTheory
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CuspDecay
variable {D : D7} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {V : HSp D}
namespace GlobalTheory.CuspDecay
namespace IsRapidDecay
theorem _root_.solution {φ ψ : GA D V → ℂ} (h : IsRapidDecay θ V φ)
    (hψ : ∀ γ ∈ GQ V, ∀ g, ψ (γ * g) = ψ g) {N : ℕ} {C : ℝ} (hC : ∀ g, ‖ψ g‖ ≤ C * (height θ V g : ℝ) ^ N) :
    ∃ B : ℝ, ∀ g, ‖ψ g‖ * ‖φ g‖ ≤ B := by
  obtain ⟨C', hC'⟩ := h N
  refine ⟨|C| * 2 ^ N * C', fun g => ?_⟩
  obtain ⟨γ, hγ, hle⟩ := exists_height_le (θ := θ) g
  have h1 : (height θ V (γ * g) : ℝ) ≤ 2 * (quotHeight θ V g : ℝ) := by exact_mod_cast hle
  have h2 : ‖ψ g‖ ≤ |C| * (2 * (quotHeight θ V g : ℝ)) ^ N := by
    rw [← hψ γ hγ g]
    exact (hC _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (NNReal.coe_nonneg _) h1 N)
      (pow_nonneg (NNReal.coe_nonneg _) N) (abs_nonneg _))
  calc ‖ψ g‖ * ‖φ g‖ ≤ |C| * (2 * (quotHeight θ V g : ℝ)) ^ N * ‖φ g‖ :=
        mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = |C| * 2 ^ N * (‖φ g‖ * (quotHeight θ V g : ℝ) ^ N) := by rw [mul_pow]; ring
    _ ≤ |C| * 2 ^ N * C' := mul_le_mul_of_nonneg_left (hC' g) (by positivity)
end IsRapidDecay
end GlobalTheory.CuspDecay
