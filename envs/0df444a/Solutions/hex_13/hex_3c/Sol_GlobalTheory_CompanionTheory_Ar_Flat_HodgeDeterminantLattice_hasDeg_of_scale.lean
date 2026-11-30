-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.hasDeg_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:36:00.206121+00:00
-- url     : https://prove2.me/submissions/81b1f403-2cab-40af-8591-37173a968b07

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj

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
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
theorem _root_.solution {M L : Lat ξ Ω} {c : Ω} (hc : c ≠ 0)
    (h : ∀ p s, M.IsGenAt p s → L.IsGenAt p (c * s)) {ϖ : Ω} {Γ : FibreCurve ξ ϖ} {d : ℤ} (hM : Γ.HasDeg M d) :
    Γ.HasDeg L d := by
  obtain ⟨e, f, t, he, hf, ht, hfin, hd⟩ := hM
  exact ⟨c * e, fun i => c * f i, t, h _ _ he, fun i => ⟨(hf i).1, h _ _ (hf i).2⟩,
    fun i => by rw [mul_div_mul_left _ _ hc]; exact ht i, hfin, hd⟩
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
