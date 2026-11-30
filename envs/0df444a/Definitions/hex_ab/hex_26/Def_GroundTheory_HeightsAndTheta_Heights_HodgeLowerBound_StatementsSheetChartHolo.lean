-- Prove2me | Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:27:14.111482+00:00
-- url     : https://prove2.me/theorems/ab265a2b-7f97-5479-b11b-9c316efcfaac
-- title:
--   Statements Sheet Chart Holo
-- statement:
--   Definitions and structural lemmas for Statements Sheet Chart Holo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsSheetChartHolo.lean

import Mathlib
import Definitions.hex_e6.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuSheetLeviNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
def SheetChartHolo.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (n : ℕ)
    (M : CxModel P n) (R : RegChartData M.atlas) (Q : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)),
    ∀ᵐ y : Fin n → ℂ, ∀ (w : ((k : K) → ι k) → ℂ) (γ : (Fin n → ℂ) → (Σ k, ι k) → ℂ),
      IsSheet P Q y w γ → ∃ j : Fin R.N, M.proj (γ y) ∈ (R.chart j).source ∧ M.proj (γ y) ∈ R.Yo ∧
        ∀ᶠ y' in 𝓝 y, M.proj (γ y') ∈ (R.chart j).source ∧
          DifferentiableAt ℂ (fun y'' => R.chart j (M.proj (γ y''))) y'
namespace Line
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


