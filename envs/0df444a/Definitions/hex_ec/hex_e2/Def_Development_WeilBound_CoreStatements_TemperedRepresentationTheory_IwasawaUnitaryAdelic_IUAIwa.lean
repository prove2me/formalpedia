-- Prove2me | Definitions.hex_ec.hex_e2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
-- name    : Development_WeilBound_CoreStatements_TemperedRepresentationTheory_IwasawaUnitaryAdelic_IUAIwa
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:49:57.989052+00:00
-- url     : https://prove2.me/theorems/ece24393-231e-44b7-bb85-f769d183999c
-- title:
--   IUAIwa
-- statement:
--   Definitions and structural lemmas for IUAIwa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/IwasawaUnitaryAdelic/IUAIwa.lean

import Mathlib
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace PositivityTheory.Tls2.Iua
def IwaOn {n : ℕ} (G : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∀ g ∈ G, ∃ k ∈ GlobalTheory.LinRed.maxCpt G, ∃ s ∈ G,
    g = k * s ∧ (Uᴴ * s * U).BlockTriangular id
def AdmG {n : ℕ} (G : Set (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsURepOn G σ → Formalism.MainNotions.S.IsIrredOn G σ →
    ∀ (S : Submodule ℂ H) [FiniteDimensional ℂ S], GlobalTheory.LinRed.IsKStable G σ S → ∀ v ∈ S,
      ∃ Y : Submodule ℂ H, FiniteDimensional ℂ Y ∧ Module.finrank ℂ Y ≤ Module.finrank ℂ S ^ 2 + 1 ∧ v ∈ Y ∧
        ∀ T : H →L[ℂ] H, (∀ k ∈ GlobalTheory.LinRed.maxCpt G, ∀ u, T (σ k u) = σ k (T u)) → ∀ y ∈ Y, T y ∈ Y
def IUAIwa : Prop :=
  ∀ (n : ℕ) (G : Set (Matrix (Fin n) (Fin n) ℂ)), GlobalTheory.LinRed.IsLinRed G → IwaOn G →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), Formalism.MainNotions.S.IsURepOn G σ → Formalism.MainNotions.S.IsIrredOn G σ →
        GlobalTheory.LinRed.IsAdmOn G σ
end PositivityTheory.Tls2.Iua


