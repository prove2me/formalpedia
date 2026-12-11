-- Prove2me | solution 1 for GlobalTheory.GramAt.sumV_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T21:01:41.744578+00:00
-- url     : https://prove2.me/submissions/6a97bd29-8510-4c20-b0e7-9d9134a98ead

import Mathlib
import Definitions.hex_ee.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushEquivPolPull
import Definitions.hex_67.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateModuleGramRelationsBlocksOrthogonal
import Theorems.hex_96.hex_0c.Thm_GlobalTheory_GramAt_exists_inverse_tateModule_sum_up_to_integer
import Theorems.hex_99.hex_da.Thm_GlobalTheory_GramAt_bijective_of_inverse
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.EigenSplit GlobalTheory.CompHt GlobalTheory.CM GlobalTheory.FlatCM GlobalTheory.PointMap
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GramAt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
  {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}
variable {ℓ : ℕ} [Fact ℓ.Prime] {C : Type} [Field C] {v : Valuation C ℝ≥0} {O : Type} [CommRing O] [Algebra O C]
  (hv : v.Integers O) (ε : Eps ℓ C) (i : K →+* C) (X : CMObj H K ρ σ₁ p q) [IsAlgClosed C] [CharZero C]
variable [Algebra ℤ_[ℓ] C]
namespace GlobalTheory.GramAt
theorem _root_.solution : letI := H.starRing
    Function.Bijective fun z : (Fin p → (pointA hv ε i X true).V) × (Fin q → (pointA hv ε i X false).V) =>
      ∑ k, phiVP hv ε i X k (z.1 k) + ∑ k, phiVQ hv ε i X k (z.2 k) := by
  letI := H.starRing
  obtain ⟨N, hN, h⟩ := exists_inverse_tateModule_sum_up_to_integer X
  obtain ⟨ψ, ψ', h1, h2⟩ := h ℓ C v O hv ε i
  exact bijective_of_inverse (A := pointA hv ε i X true) (A' := pointA hv ε i X false) (B := pointB hv ε i X)
    (phiTP hv ε i X) (phiTQ hv ε i X) hN ψ ψ' h1 h2
end GlobalTheory.GramAt
