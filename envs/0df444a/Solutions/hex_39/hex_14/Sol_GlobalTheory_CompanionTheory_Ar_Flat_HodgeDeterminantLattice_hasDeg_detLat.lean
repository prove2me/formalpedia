-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice.hasDeg_detLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:43.484311+00:00
-- url     : https://prove2.me/submissions/ede6ddab-a8bf-46a7-adb3-637d3cf14b5a

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_76.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_isGenAt_change
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_hasDeg_of_scale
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
theorem _root_.solution {L : Lat ξ F} {u u' : Fin r → F} (hu : LinearIndependent Ω u) (hu' : LinearIndependent Ω u')
    (hsp : ∀ i, u' i ∈ Submodule.span Ω (Set.range u)) {ϖ : Ω} {Γ : FibreCurve ξ ϖ} {d : ℤ}
    (h : Γ.HasDeg (detLat L u') d) : Γ.HasDeg (detLat L u) d := by
  choose B hB using fun i => (Submodule.mem_span_range_iff_exists_fun Ω).1 (hsp i)
  have hB' : ∀ i, u' i = ∑ j, Matrix.of B i j • u j := fun i => (hB i).symm
  exact hasDeg_of_scale (det_ne_zero (A := Matrix.of B) (u := u) (by simpa only [← hB'] using hu'))
    (fun _ _ => isGenAt_change hu hu' hB') h
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeDeterminantLattice
