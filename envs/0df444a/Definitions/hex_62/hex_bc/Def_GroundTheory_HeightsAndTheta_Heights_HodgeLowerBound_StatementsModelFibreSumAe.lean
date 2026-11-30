-- Prove2me | Definitions.hex_62.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelFibreSumAe
-- name    : GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelFibreSumAe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:48:51.893457+00:00
-- url     : https://prove2.me/theorems/62bccdb8-2235-5417-8a43-8fb34836075d
-- title:
--   Statements Model Fibre Sum Ae
-- statement:
--   Definitions and structural lemmas for Statements Model Fibre Sum Ae, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/StatementsModelFibreSumAe.lean

import Mathlib
import Definitions.hex_b9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ModelProjObjects
import Definitions.hex_d0.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeH
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
def ModelFibreSumAe.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (e : ℕ)
    (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)) (L : HermLine ι) (c : ℝ)
    (N : Set ((Σ k, ι k) → ℂ)) (E : Set M.Xc) (v : M.Xc → ℝ) (g : ((Σ k, ι k) → ℂ) → ℝ),
    IsArithVar P (e + 1) → IsGoodProj P Ψ → IsSmoothHerm L → IsPtsNull P e N →
    (∀ j, volume ((M.atlas.chart j).target ∩ (M.atlas.chart j).symm ⁻¹' E) = 0) →
    (∀ z ∈ mcPts P, z ∉ N → M.proj z ∉ E → g z = v (M.proj z)) →
    ∀ᵐ y, ∑ᶠ w ∈ fibre P Ψ y, sheetDensity P Ψ (fun (_ : Fin e) z => c * Real.log (L.h z)) g y w =
      ∑ᶠ x ∈ modelQ M Ψ ⁻¹' {y} \ modelBad M Ψ E,
        v x * pushDens M.atlas (fun (_ : Fin e) => modelPot M L c) (modelQ M Ψ) x
namespace Line
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
end Line
end GroundTheory.Heights₂.Heights.LowerBoundFree


