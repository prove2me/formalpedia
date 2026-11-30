-- Prove2me | solution 1 for Formalism.MainNotions.N.cj_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:48:01.935056+00:00
-- url     : https://prove2.me/submissions/2bb2e46b-5fe6-4266-9f4c-1f2b70a1fc67

import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Theorems.hex_62.hex_6e.Thm_Formalism_MainNotions_N_multV_nonneg
import Theorems.hex_99.hex_50.Thm_Formalism_MainNotions_N_isJumpV_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.WeaklyAdmissibleFiltrations Module TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [IsTopologicalRing LL]
    [CommRing O] [Algebra O LL]
variable {PD}
namespace Formalism.MainNotions.N
theorem _root_.solution (hF : Formalism.MainNotions.TruncatedSeriesCountingIdentities.FontaineAt PD LL O) {S : (K →ₐ[Qp] LL) → Set ℤ}
    (A₀ A₁ A₂ : GRep G Qp LL O) (ι : A₀.V →ₗ[LL] A₁.V) (π : A₁.V →ₗ[LL] A₂.V)
    (h1 : ∀ g x, ι (A₀.ρ g x) = A₁.ρ g (ι x)) (h2 : ∀ g x, π (A₁.ρ g x) = A₂.ρ g (π x))
    (h3 : Function.Injective ι) (h4 : Function.Surjective π) (h5 : LinearMap.range ι = LinearMap.ker π)
    (hA : CJ PD A₁ S) : CJ PD A₀ S ∧ CJ PD A₂ S := by
  obtain ⟨hF1, -, -, hF4⟩ := hF
  unfold CJ JumpsInV at hA ⊢
  obtain ⟨c1, j1⟩ := hA
  obtain ⟨c0, c2, hm⟩ := (hF1 A₀ A₁ A₂ ι π h1 h2 h3 h4 h5).1 c1
  refine ⟨⟨c0, fun τ a ha => j1 τ a ?_⟩, ⟨c2, fun τ a ha => j1 τ a ?_⟩⟩
  · have e0 := (isJumpV_iff PD A₀.ρ (hF4 A₀ c0) τ a).1 ha
    have n2 := multV_nonneg PD A₂.ρ (hF4 A₂ c2) τ a
    exact (isJumpV_iff PD A₁.ρ (hF4 A₁ c1) τ a).2 (by rw [hm τ a]; omega)
  · have e2 := (isJumpV_iff PD A₂.ρ (hF4 A₂ c2) τ a).1 ha
    have n0 := multV_nonneg PD A₀.ρ (hF4 A₀ c0) τ a
    exact (isJumpV_iff PD A₁.ρ (hF4 A₁ c1) τ a).2 (by rw [hm τ a]; omega)
end Formalism.MainNotions.N
