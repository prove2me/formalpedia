-- Prove2me | Definitions.hex_ba.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SliceFacts
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SliceFacts
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:56:13.202769+00:00
-- url     : https://prove2.me/theorems/ba3dfb92-a9f5-5772-ad7a-7af6dcda9f3f
-- title:
--   Slice Facts
-- statement:
--   Definitions and structural lemmas for Slice Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SliceFacts.lean

import Definitions.hex_ba.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_PartCharInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.Ald
variable {F : Type} [Field F] [NumberField F]
def slice0 (κ' κ'' : Type) : ((κ' ⊕ κ'' → AF F) → ℂ) →ₗ[ℂ] ((κ' → AF F) → ℂ) where
  toFun Ψ x' := Ψ (Sum.elim x' 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def SliceFacts : Prop := ∀ (F : Type) [Field F] [NumberField F] (κ' κ'' : Type) [Fintype κ'] [Fintype κ''],
  (∀ Ψ ∈ schA F (κ' ⊕ κ''), slice0 κ' κ'' Ψ ∈ schA F κ') ∧
  (∀ l ∈ (adeleClass F).adm κ', l ∘ₗ slice0 κ' κ'' ∈ (adeleClass F).adm (κ' ⊕ κ'')) ∧
  (∃ φ₀ ∈ schA F κ'', φ₀ 0 = 1 ∧ ∀ μ'' : @Measure (κ'' → AF F) (borel _),
    @Measure.IsAddHaarMeasure _ _ _ (borel _) μ'' → ∫⁻ x, ‖φ₀ x‖ₑ ^ 2 ∂μ'' ≠ 0 ∧ ∫⁻ x, ‖φ₀ x‖ₑ ^ 2 ∂μ'' ≠ ⊤) ∧
  ∀ (μ' : @Measure (κ' → AF F) (borel _)) (μ'' : @Measure (κ'' → AF F) (borel _)),
    @Measure.IsAddHaarMeasure _ _ _ (borel _) μ' → @Measure.IsAddHaarMeasure _ _ _ (borel _) μ'' →
    ∃ μ : @Measure (κ' ⊕ κ'' → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ ∧
      ∀ φ' ∈ schA F κ', ∀ φ'' ∈ schA F κ'', ∫⁻ x, ‖boxFun φ' φ'' x‖ₑ ^ 2 ∂μ = (∫⁻ x, ‖φ' x‖ₑ ^ 2 ∂μ') * ∫⁻ x, ‖φ'' x‖ₑ ^ 2 ∂μ''
end PositivityTheory.SiegelWeilFormula.Ald
end


