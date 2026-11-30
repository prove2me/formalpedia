-- Prove2me | Definitions.hex_74.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StUnipotentCentral
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StUnipotentCentral
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-25T04:19:48.3471+00:00
-- url     : https://prove2.me/theorems/741f522c-36c6-4f12-b5d2-e350196a5a46
-- title:
--   St Unipotent Central
-- statement:
--   Definitions and structural lemmas for St Unipotent Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/StUnipotentCentral.lean

import Mathlib
import Definitions.hex_c6.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StUnipotentCoordProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField GroundTheory.Automorphic Module Matrix Topology
noncomputable section
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
def UnipotentCentral.Statement (h : HermitianForm F E W) (v : Basis ι E W) : Prop :=
  ∀ (D : ℕ) (La : AddSubgroup W) (x₀ w₀ : W), IsDIntegral h D La → x₀ ∈ La →
    IsHyperbolicPair h x₀ w₀ → ∀ K₁ : Set (InfinitePlace E → ι → ℂ), IsCompact K₁ →
    ∃ K : Set (InfinitePlace E → ι → ℂ), IsCompact K ∧ ∀ n : unipRadical h v x₀,
      (∃ t : InfinitePlace E → ℂ, unipCoord h v x₀ w₀ n - (fun w => t w • vecAt v x₀ w) ∈ K₁) →
      ∃ δ : unipRadical h v x₀, (δ : archUnitary h v) ∈ vecStabGroup h v La x₀ ∧
        unipCoord h v x₀ w₀ (δ * n) ∈ K
section Inhabitants
open GaussianPlane
end Inhabitants
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


