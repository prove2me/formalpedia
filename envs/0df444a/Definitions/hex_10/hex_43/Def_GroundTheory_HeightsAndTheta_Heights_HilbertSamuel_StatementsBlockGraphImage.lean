-- Prove2me | Definitions.hex_10.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphImage
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockGraphImage
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:39:42.139051+00:00
-- url     : https://prove2.me/theorems/10433e19-bd63-5566-990f-986a7176dbd6
-- title:
--   Statements Block Graph Image
-- statement:
--   Definitions and structural lemmas for Statements Block Graph Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsBlockGraphImage.lean

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_01.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImage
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
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
section Objects
variable {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)]
def blockForms {κ : Type} (k₀ : K) (M : Matrix (Ix κ) (ι k₀) ℤ) : (Σ k, GlobalTheory κ k) → MRing ι :=
  fun q => ∑ i, C (M q i) * X ⟨k₀, i⟩
end Objects
def BlockGraphImage.Statement : Prop :=
  ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Ω : Type) [Field Ω] [CharZero Ω]
    (κ : Type) [Fintype κ] (y : (Σ k, ι k) → Ω) (k₀ : K) (M : Matrix (Ix κ) (ι k₀) ℤ)
    (N : Matrix (ι k₀) (Ix κ) ℤ) (x : Ix κ → Ω),
    IsBlockImage y k₀ M N x →
    imageZ (inrV (ι := ι) (ι₂ := GlobalTheory κ)) (graphIdeal (mCoordIdeal y) (blockForms k₀ M)) = coordIdeal ℤ x
end GroundTheory.Heights₂.Heights.HilbertSamuel
end


