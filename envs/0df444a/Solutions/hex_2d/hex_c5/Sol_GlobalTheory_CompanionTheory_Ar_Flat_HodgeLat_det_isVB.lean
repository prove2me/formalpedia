-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.det_isVB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:48:27.416848+00:00
-- url     : https://prove2.me/submissions/40053d77-8f17-49a2-a469-897999676491

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_88.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_detLat_isVB
import Theorems.hex_8c.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeLat_quot_isVB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
open HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
  {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ} (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω)
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
theorem _root_.solution (hσ : ∀ (p : Cpt ξ) (a : 𝓞 E), σ (a : E) ∈ regAt ξ p) {u : Fin r → V × Module.Dual Ω V}
    (hu : LinearIndependent Ω u) (hsp : Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ) :
    (detLat (𝓗.quot σ) u).IsVB 1 ⊤ := detLat_isVB (𝓗.quot_isVB σ hσ) hu hsp
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
