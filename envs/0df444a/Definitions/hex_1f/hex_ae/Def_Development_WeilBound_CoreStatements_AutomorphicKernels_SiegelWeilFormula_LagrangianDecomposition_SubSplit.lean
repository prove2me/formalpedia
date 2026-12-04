-- Prove2me | Definitions.hex_1f.hex_ae.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SubSplit
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SubSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:05:56.552524+00:00
-- url     : https://prove2.me/theorems/1faea4fc-0013-51ef-b5be-6b7fcc873d66
-- title:
--   Sub Split
-- statement:
--   Definitions and structural lemmas for Sub Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SubSplit.lean

import Definitions.hex_ba.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SliceFacts
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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
def OpBox : Prop := ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
  ∀ (κ' κ'' : Type) [Fintype κ'] [Fintype κ''] (W : Type) [AddCommGroup W] [Module (AF F) W] (B : W → W → AF F)
    (dd : Darboux B (κ' ⊕ κ'')) (G : Type) [Group G] (act : G → W → W)
    (om : G →* Module.End ℂ ((κ' ⊕ κ'' → AF F) → ℂ)),
    IsSplitting (adeleClass F) ψ dd act om →
    (∀ u v : κ'' → AF F, ∃ w, dd.e w = (Sum.elim (0 : κ' → AF F) u, Sum.elim (0 : κ' → AF F) v)) →
    ∀ x : G, (∀ w, (dd.e w).1 ∘ Sum.inl = 0 → (dd.e w).2 ∘ Sum.inl = 0 → act x w = w) →
    ∀ φ₀ ∈ schA F κ'', φ₀ 0 = 1 →
      (∀ Ψ ∈ schA F (κ' ⊕ κ''), slice0 κ' κ'' (om x Ψ) = slice0 κ' κ'' (om x (boxFun (slice0 κ' κ'' Ψ) φ₀))) ∧
      ∀ φ' ∈ schA F κ', ∀ φ'' ∈ schA F κ'',
        om x (boxFun φ' φ'') = boxFun (slice0 κ' κ'' (om x (boxFun φ' φ₀))) φ''
def SubSplit : Prop := ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
  ∀ (κ' κ'' : Type) [Fintype κ'] [Fintype κ''] (W W' : Type) [AddCommGroup W] [Module (AF F) W] [AddCommGroup W']
    [Module (AF F) W'] (B : W → W → AF F) (B' : W' → W' → AF F) (dd : Darboux B (κ' ⊕ κ'')) (dd' : Darboux B' κ')
    (emb : W' → W), (∀ w', dd.e (emb w') = (Sum.elim (dd'.e w').1 0, Sum.elim (dd'.e w').2 0)) →
  ∀ (G G' : Type) [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G'] (act : G → W → W)
    (act' : G' → W' → W') (j : G' →* G), Continuous j → (∀ g w', act (j g) (emb w') = emb (act' g w')) →
  ∀ (om : G →* Module.End ℂ ((κ' ⊕ κ'' → AF F) → ℂ)) (om' : G' →* Module.End ℂ ((κ' → AF F) → ℂ)),
    IsUSplitting (adeleClass F) ψ dd act om →
  ∀ φ₀ ∈ schA F κ'', φ₀ 0 = 1 →
    (∀ μ'' : @Measure (κ'' → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ'' →
      ∫⁻ x, ‖φ₀ x‖ₑ ^ 2 ∂μ'' ≠ 0 ∧ ∫⁻ x, ‖φ₀ x‖ₑ ^ 2 ∂μ'' ≠ ⊤) →
    (∀ g, ∃ φ₁ ∈ schA F κ'', φ₁ 0 = 1 ∧
      (∀ μ'' : @Measure (κ'' → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ'' →
        ∫⁻ x, ‖φ₁ x‖ₑ ^ 2 ∂μ'' = ∫⁻ x, ‖φ₀ x‖ₑ ^ 2 ∂μ'') ∧
      ∀ φ' ∈ schA F κ', om (j g) (boxFun φ' φ₀) = boxFun (om' g φ') φ₁) →
    IsUSplitting (adeleClass F) ψ dd' act' om'
end PositivityTheory.SiegelWeilFormula.Ald
end


