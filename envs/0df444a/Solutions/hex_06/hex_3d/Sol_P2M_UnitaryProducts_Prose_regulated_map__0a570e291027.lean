-- Prove2me | solution 1 for P2M_UnitaryProducts_Prose_regulated_map__0a570e291027
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:52.345623+00:00
-- url     : https://prove2.me/submissions/6edd799d-5dde-4b34-b550-83c3d8e18cda

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution {H G : ℝ → 𝕄} {a b : ℝ} (hH : Regulated H a b) (hG : Regulated G a b)
    (f : 𝕄 × 𝕄 → 𝕄) (hf : Continuous f) : Regulated (fun t ↦ f (H t, G t)) a b :=
  ⟨fun t ht ↦ ⟨_, hf.continuousAt.tendsto.comp
    ((hH.1 t ht).choose_spec.prodMk_nhds (hG.1 t ht).choose_spec)⟩,
    fun t ht ↦ ⟨_, hf.continuousAt.tendsto.comp
      ((hH.2 t ht).choose_spec.prodMk_nhds (hG.2 t ht).choose_spec)⟩⟩
end UnitaryProducts.Prose
