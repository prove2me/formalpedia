-- Prove2me | Definitions.hex_bd.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinSplitOfNarrow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinSplitOfNarrow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:30:57.642709+00:00
-- url     : https://prove2.me/theorems/bdce7f8f-bf5b-50ef-af87-dbfd6939e31f
-- title:
--   Fin Split Of Narrow
-- statement:
--   Definitions and structural lemmas for Fin Split Of Narrow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinSplitOfNarrow.lean

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.BernBridge.Split
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitLoc.Unr
def NarrowBernstein : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b : ℕ)
    (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ → IsUnitaryChar χ₂ →
    (a ≠ b ∨ χ₁ ≠ χ₂) → (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible
def IndIrredLt : Prop :=
  ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' : ℕ) (α β : kˣ →* ℂˣ), (∀ x, ‖(α x : ℂ)‖ = 1) → (∀ x, ‖(β x : ℂ)‖ = 1) →
    IsSmoothChar α → IsSmoothChar β → a' < a →
    ∀ N : Submodule ℂ (GL (Fin (a + a')) k → ℂ), N ≤ indSp a a' α β → (∀ h₁, ∀ F ∈ N, rtr h₁ F ∈ N) →
      N = ⊥ ∨ N = indSp a a' α β
section Onto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end Onto
section Global
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.KCo PositivityTheory.ThK.SplitDict PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
local instance measFv {F : Type} [Field F] [NumberField F] (v : Pl F) : MeasurableSpace (Fv F v) := borel _
local instance borelFv {F : Type} [Field F] [NumberField F] (v : Pl F) : BorelSpace (Fv F v) := ⟨rfl⟩
end Global
end GlobalTheory.CompanionTheory.BernBridge.Split


