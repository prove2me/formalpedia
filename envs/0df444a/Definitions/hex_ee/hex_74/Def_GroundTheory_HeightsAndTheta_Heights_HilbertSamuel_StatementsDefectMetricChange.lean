-- Prove2me | Definitions.hex_ee.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDefectMetricChange
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDefectMetricChange
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:32:17.67951+00:00
-- url     : https://prove2.me/theorems/ee7477c9-b011-419c-96fd-8d6712e47a26
-- title:
--   Statements Defect Metric Change
-- statement:
--   Definitions and structural lemmas for Statements Defect Metric Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsDefectMetricChange.lean

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics
noncomputable section
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
def HSMDatum.withMetric (d : HSMDatum D Ω κ) (m : ConeMetric ℂ (Ix κ)) (P0 : Ideal (MRing (GlobalTheory κ)))
    (hs : IsSmoothMetric m) (hc : IsConjInvariant m) (hle : P0 ≤ coordIdeal ℤ d.x)
    (hp : IsSemipositiveRel P0 (coordIdeal ℤ d.x) (HermLine.ofCone m)) : HSMDatum D Ω κ :=
  { d with m := m, P0 := P0, smooth := hs, conjInv := hc, normalForm_baseLattice_le_dualSpan_sup_line := hle, semipos := hp }
def DefectMetricChange.Statement : Prop :=
  ∀ (D : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (I : AllFam) (d : HSMDatum D Ω κ)
    (m₁ : ConeMetric ℂ (Ix κ)) (P0₁ : Ideal (MRing (GlobalTheory κ))) (hs : IsSmoothMetric m₁)
    (hc : IsConjInvariant m₁) (hle : P0₁ ≤ coordIdeal ℤ d.x)
    (hp : IsSemipositiveRel P0₁ (coordIdeal ℤ d.x) (HermLine.ofCone m₁)) (e : Fin (D + 1) → Ix κ),
    I.IsFamily → IsProjFrame d.x e →
    (fun n => hsDefect D (resChi (d.withMetric m₁ P0₁ hs hc hle hp)) (top I d.x m₁ D) n -
        hsDefect D (resChi d) (top I d.x d.m D) n) =o[atTop] pw D
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


