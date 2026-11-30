-- Prove2me | solution 1 for GroundTheory.Global.exists_summable_bound_adelicFourier_inv_smul_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:18:47.569232+00:00
-- url     : https://prove2.me/submissions/00cd25ae-409f-4166-afb0-949f6ed00c0f

import Mathlib
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Theorems.hex_48.hex_d3.Thm_GroundTheory_Global_exists_summable_bound_smul_algebraMap
import Theorems.hex_4e.hex_e0.Thm_GroundTheory_Global_adelicFourier_mem_schwartzBruhat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical nonZeroDivisors Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ}
    (hF : F ∈ schwartzBruhat K) {C : Set (IdeleGroup K)} (hC : IsCompact C) :
    ∃ u : K → ℝ, Summable u ∧ ∀ a ∈ C, ∀ ξ : K,
      ‖adelicFourier K F (a⁻¹ • algebraMap K 𝔸[K] ξ)‖ ≤ u ξ := by
  obtain ⟨u, hu, hFu⟩ := exists_summable_bound_smul_algebraMap
    (adelicFourier_mem_schwartzBruhat hF) hC.inv
  exact ⟨u, hu, fun a ha ξ ↦ hFu a⁻¹ (Set.inv_mem_inv.mpr ha) ξ⟩
end GroundTheory.Global
