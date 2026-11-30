-- Prove2me | Definitions.hex_4d.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeLeviCharts
-- name    : GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeLeviCharts
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:46:04.438009+00:00
-- url     : https://prove2.me/theorems/4de09793-acc7-503c-91e5-865b9386d943
-- title:
--   St APrime Levi Charts
-- statement:
--   Definitions and structural lemmas for St APrime Levi Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/StAPrimeLeviCharts.lean

import Mathlib
import Definitions.hex_40.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_StAPrimeMarginCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GroundTheory.Heights₂.Heights.LowerBoundFree
open ReciprocityTheory.AnForm (levi)
def APrimeLeviCharts.Statement : Prop :=
  ∀ (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (K : Type) [Fintype K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (E : Ψ → Type) [∀ τ, AddCommGroup (E τ)]
    [∀ τ, Module Ω (E τ)] (D : ComponentData II Ψ K ι Ω E) (M : XModel D)
    (C : GroundTheory.Heights₂.Heights.Regular.PotentialCharts M.atlas) (k : Fin C.N),
    ∃ Q : (Fin D.n → ℂ) → (Fin D.n → ℂ) → ℝ,
      ContinuousOn (fun p : (Fin D.n → ℂ) × (Fin D.n → ℂ) => Q p.1 p.2)
        ((C.chart k).target ×ˢ Set.univ) ∧
      ∀ z ∈ mcPts (mCoordIdeal D.y), M.proj z ∈ (C.chart k).source → ∀ w v,
        IsChartVel M (C.chart k) z w v →
          levi (fun y => Real.log (D.A'.h y)) z w = Q (C.chart k (M.proj z)) v
section Inhabitants
end Inhabitants
end GroundTheory.Heights₂.Heights.NineStatements


