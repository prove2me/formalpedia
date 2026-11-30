-- Prove2me | Definitions.hex_2f.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelPtsIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:26:35.486522+00:00
-- url     : https://prove2.me/theorems/2f635dbf-756e-59fe-9534-bef83ad888f2
-- title:
--   Statements Model Pts Integrable
-- statement:
--   Definitions and structural lemmas for Statements Model Pts Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsModelPtsIntegrable.lean

import Mathlib
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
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
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (IsCompatChart)
def ModelPtsIntegrable.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (M : CxModel P e) (n : ℕ) (ψ : Fin n → OpenPartialHomeomorph M.Xc (Fin e → ℂ)) (L : HermLine ι) (c : ℝ)
    (N : Set ((Σ k, ι k) → ℂ)) (E : Set M.Xc) (v : M.Xc → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ),
    IsArithVar P (e + 1) → IsSmoothHerm L → IsPtsNull P e N →
    (∀ j, IsCompatChart M.atlas (ψ j)) → (∀ x, ∃ j, x ∈ (ψ j).source) →
    (∀ j, volume ((ψ j).target ∩ (ψ j).symm ⁻¹' E) = 0) →
    (∀ j, ∀ Q ⊆ (ψ j).target, IsCompact Q → IntegrableOn (fun y => v ((ψ j).symm y)) Q) →
    (∀ z ∈ mcPts P, z ∉ N → M.proj z ∉ E → g z = v (M.proj z)) →
      IsPtsIntegrable P (fun (_ : Fin e) z => c * Real.log (L.h z)) g
namespace Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


