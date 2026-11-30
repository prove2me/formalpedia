-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData.isHolTo_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:15.204133+00:00
-- url     : https://prove2.me/submissions/51e8fe4d-421f-414b-b373-0d3ea3632f60

import Mathlib
import Definitions.hex_24.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsDiffOf
import Definitions.hex_31.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_EllipticFibrePrincipalData
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj UpperHalfPlane
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
theorem _root_.solution {g : ℕ} {X : Scheme.{0}} {e : (Fin g → ℂ) → (Sp ℂ ⟶ X)}
    (h : IsHolTo ((Set.univ : Set (Fin 0 → ℂ)) ×ˢ (Set.univ : Set (Fin g → ℂ))) fun bz => e bz.2) :
    IsHolTo Set.univ e := by
  intro U f
  obtain ⟨h₁, h₂⟩ := h U f
  have hd : Differentiable ℂ fun z : Fin g → ℂ => ((0 : Fin 0 → ℂ), z) := by fun_prop
  refine ⟨?_, ?_⟩
  · have e₁ : {b ∈ Set.univ | ⊤ ≤ e b ⁻¹ᵁ U} = (fun z : Fin g → ℂ => ((0 : Fin 0 → ℂ), z)) ⁻¹'
        {b ∈ (Set.univ : Set (Fin 0 → ℂ)) ×ˢ (Set.univ : Set (Fin g → ℂ)) | ⊤ ≤ e b.2 ⁻¹ᵁ U} :=
      Set.ext fun z => ⟨fun h => And.intro (And.intro trivial trivial) h.2, fun h => And.intro trivial h.2⟩
    rw [e₁]
    exact h₁.preimage hd.continuous
  · have := h₂.comp (s := {b ∈ Set.univ | ⊤ ≤ e b ⁻¹ᵁ U}) hd.differentiableOn
      fun z hz => ⟨⟨trivial, trivial⟩, hz.2⟩
    exact this
end GlobalTheory.IndefiniteRowSideFullHecke.EllipticFibrePrincipalData
