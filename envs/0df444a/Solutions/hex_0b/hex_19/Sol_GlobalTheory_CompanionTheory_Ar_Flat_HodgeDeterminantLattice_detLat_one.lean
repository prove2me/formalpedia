-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.detLat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:39:26.241716+00:00
-- url     : https://prove2.me/submissions/daaac134-f675-4993-94f2-791553921ffa

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {F : Type} [AddCommGroup F] [Module Ω F] {r : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
theorem _root_.solution (M : Lat ξ F) {u : F} (hu : u ≠ 0) (p : Cpt ξ) {s : Ω} (hs : s ≠ 0)
    (h : M p = Submodule.span (regAt ξ p) {s • u}) :
    detLat M (fun _ : Fin 1 => u) p = Submodule.span (regAt ξ p) {s} := by
  have := detLat_of_frame (L := M) (u := fun _ : Fin 1 => u) (by rwa [linearIndependent_unique_iff]) (p := p)
    (A := Matrix.of fun _ _ => s) ⟨by rw [linearIndependent_unique_iff]; simpa [hs] using hu, by simp [h]⟩
  simpa using this.2
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
