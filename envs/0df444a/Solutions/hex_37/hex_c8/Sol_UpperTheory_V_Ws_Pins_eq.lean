-- Prove2me | solution 1 for UpperTheory.V.Ws.Pins.eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:02:38.264247+00:00
-- url     : https://prove2.me/submissions/14324872-ccdb-4b26-aa47-7f0b28efcb56

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_e6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
import Theorems.hex_6b.hex_54.Thm_UpperTheory_V_Ws_adicCont_units
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Ws
namespace UpperTheory.V.Ws
namespace Pins
theorem _root_.solution {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] {I : Subgroup G} {S : Set G} (h : Pins l I S)
    {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (h0 : (l : R) = 0) (ψ ψ' : G →* Rˣ)
    (hc : AdicCont (maximalIdeal R) fun g => ((ψ g : Rˣ) : R)) (hc' : AdicCont (maximalIdeal R) fun g => ((ψ' g : Rˣ) : R))
    (h1 : ∀ g ∈ I, ((ψ g : Rˣ) : R) - 1 ∈ maximalIdeal R) (h1' : ∀ g ∈ I, ((ψ' g : Rˣ) : R) - 1 ∈ maximalIdeal R)
    (hS : ∀ g ∈ S, ψ g = ψ' g) : ∀ g ∈ I, ψ g = ψ' g := by
  intro g hg
  obtain ⟨χ, hχ⟩ : ∃ χ : G →* Rˣ, ∀ g, χ g = ψ g / ψ' g := ⟨ψ / ψ', fun g => rfl⟩
  have hres : ∀ u : Rˣ, (u : R) - 1 ∈ maximalIdeal R ↔
      Units.map (Ideal.Quotient.mk (maximalIdeal R) : R →* R ⧸ maximalIdeal R) u = 1 := by
    intro u
    rw [Units.ext_iff, ← Ideal.Quotient.eq]
    simp
  have hcχ : AdicCont (maximalIdeal R) fun g => ((χ g : Rˣ) : R) := by
    rw [adicCont_units] at hc hc' ⊢
    intro N
    have := (hc N).comp₂ (hc' N) (· / ·)
    convert this using 1
    ext g
    simp [hχ, map_div]
  have h1χ : ∀ g ∈ I, ((χ g : Rˣ) : R) - 1 ∈ maximalIdeal R := by
    intro g hg
    rw [hres, hχ, map_div, (hres _).1 (h1 g hg), (hres _).1 (h1' g hg), div_one]
  have hSχ : ∀ g ∈ S, χ g = 1 := by
    intro g hg
    rw [hχ, hS g hg, div_self']
  have key := h R h0 χ hcχ h1χ hSχ g hg
  rw [hχ, div_eq_one] at key
  exact key
end Pins
end UpperTheory.V.Ws
