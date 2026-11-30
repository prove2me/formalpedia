-- Prove2me | Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T23:44:13.710124+00:00
-- url     : https://prove2.me/theorems/261706f7-f361-5458-8407-541229cbca7f
-- title:
--   Haar Measure Gram GL2 Action Tensor
-- statement:
--   Definitions and structural lemmas for Haar Measure Gram GL2 Action Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HaarMeasureGramGL2ActionTensor.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.GaugeEx.HermMod
section Scale
def Scales {X : Type} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) (f : X → X)
    (m : ℝ≥0) : Prop :=
  ∃ Φ : X ≃ₜ X, ⇑Φ = f ∧ μ = m • μ.map Φ
variable {X Y : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
theorem Scales.prod [SecondCountableTopology X] [SecondCountableTopology Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {f : X → X} {g : Y → Y} {m n : ℝ≥0}
    (hf : Scales μ f m) (hg : Scales ν g n) : Scales (μ.prod ν) (Prod.map f g) (m * n) := by
  obtain ⟨Φ, rfl, h1⟩ := hf
  obtain ⟨Ψ, rfl, h2⟩ := hg
  refine ⟨Φ.prodCongr Ψ, rfl, ?_⟩
  have e : (μ.prod ν).map (Φ.prodCongr Ψ) = (μ.map Φ).prod (ν.map Ψ) :=
    (Measure.map_prod_map μ ν Φ.continuous.measurable Ψ.continuous.measurable).symm
  rw [e, mul_smul, ← Measure.prod_smul_right, ← Measure.prod_smul_left, ← h1, ← h2]
end Scale
section Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}
variable (R : Type) [CommRing R] [Algebra F R]
end Alg
end GlobalTheory.GaugeEx.HermMod


