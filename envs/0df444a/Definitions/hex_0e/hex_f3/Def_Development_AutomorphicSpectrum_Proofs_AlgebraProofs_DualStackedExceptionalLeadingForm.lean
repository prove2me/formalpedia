-- Prove2me | Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:11:42.503663+00:00
-- url     : https://prove2.me/theorems/0ef3da22-53fd-504c-b333-00985c1e82c9
-- title:
--   Dual Stacked Exceptional Leading Form
-- statement:
--   Definitions and structural lemmas for Dual Stacked Exceptional Leading Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
namespace GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section
def ev {T B : Type} [Fintype T] [CommRing B] (x y : T → B) : MRing (stackedBlocks T) →+* B :=
  eval₂Hom (Int.castRingHom _) fun
    | ⟨.inl _, t⟩ => x t
    | ⟨.inr _, t⟩ => y t
theorem dual_stable {K : Type} [Field K] [NumberField K] {i : ℕ} (F : HermLattice K i) (μ : 𝓞 K)
    (v : Fin i → K) (hv : v ∈ dualLattice F) : algebraMap (𝓞 K) K μ • v ∈ dualLattice F := by
  intro x hx
  obtain ⟨c, hc⟩ := hv x hx
  refine ⟨μ * c, ?_⟩
  rw [smul_dotProduct, ← hc, map_mul, smul_eq_mul]
def dualO {K : Type} [Field K] [NumberField K] {i : ℕ} (F : HermLattice K i) : Submodule (𝓞 K) (Fin i → K) where
  carrier := dualLattice F
  add_mem' := (dualLattice F).add_mem
  zero_mem' := (dualLattice F).zero_mem
  smul_mem' := by
    intro μ φ hφ
    rw [← algebraMap_smul K μ φ]
    exact dual_stable F μ φ hφ
end
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm


