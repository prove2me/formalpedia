-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.quot_det_bundle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:09:23.586848+00:00
-- url     : https://prove2.me/submissions/38e14eee-3747-4410-9327-dd0ab0f1b498

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_3e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeSpanIndependent
import Theorems.hex_88.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_detLat_isVB
import Theorems.hex_49.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_eigQuot_eq_span
import Theorems.hex_14.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_linearIndependent_eigProj
import Theorems.hex_e7.hex_65.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_span_eigProj
import Theorems.hex_54.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeLat_quot_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
namespace HodgeLat
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [CharZero Ω] (E : Type) [Field E] [NumberField E] (V : Type) [AddCommGroup V] [Module Ω V] [FiniteDimensional Ω V] (L : Lat ξ V) (ρ : 𝓞 E →+* Module.End Ω V) (bar : 𝓞 E ≃+* 𝓞 E) (r : ℕ) (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω) (u : Fin r → V × Module.Dual Ω V), (∀ (p : Cpt ξ) (a : 𝓞 E), σ (a : E) ∈ regAt ξ p) → LinearIndependent Ω u → Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ → (𝓗.quot σ).IsVB r (HT.eigSp 𝓗.ρH σ) ∧ (detLat (𝓗.quot σ) u).IsVB 1 ⊤ ∧ ∀ (p : Cpt ξ) (A : Matrix (Fin r) (Fin r) Ω), (𝓗.quot σ).IsFrameAt (fun i => ∑ j, A i j • u j) p → (detLat (𝓗.quot σ) u).IsGenAt p A.det := by
  intro X Ω _ ξ _ E _ _ V _ _ _ L ρ bar r 𝓗 σ u hσ hu hspan
  have hvb : (𝓗.quot σ).IsVB r (HT.eigSp 𝓗.ρH σ) := by
    intro p _
    obtain ⟨U, hpU, x, hx⟩ := 𝓗.free p
    refine ⟨U, hpU, fun i => HT.eigProj 𝓗.ρH σ (x i), HodgeDeterminantLattice.span_eigProj σ (hx p hpU), ?_⟩
    intro q _ hq
    refine ⟨HodgeDeterminantLattice.linearIndependent_eigProj σ (hx q hq), ?_⟩
    rw [HodgeLat.quot_apply]
    exact HodgeDeterminantLattice.eigQuot_eq_span σ (hx q hq) (fun a => ⟨⟨σ a, hσ q a⟩, rfl⟩)
  exact ⟨hvb, HodgeDeterminantLattice.detLat_isVB hvb hu hspan, fun p A hA => HodgeDeterminantLattice.detLat_of_frame hu hA⟩
end HodgeLat
end GlobalTheory.CompanionTheory.Ar.Flat
