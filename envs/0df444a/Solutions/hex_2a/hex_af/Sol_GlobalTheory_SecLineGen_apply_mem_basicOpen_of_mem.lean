-- Prove2me | solution 1 for GlobalTheory.SecLineGen.apply_mem_basicOpen_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:25:20.636288+00:00
-- url     : https://prove2.me/submissions/72963792-abf3-43a0-8855-557e634bbf32

import Mathlib
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_a2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SecGeneratesOfNeZeroOnClosedFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.SecLineGen
namespace GlobalTheory.SecLineGen
theorem _root_.solution {V : Type} [CommRing V] {X : Scheme.{0}} (π : X ⟶ Sp V)
    (U : X.Opens) (a : V) (g : X) (hg : g ∈ X.basicOpen (constFn π U a)) :
    π g ∈ PrimeSpectrum.basicOpen a := by
  unfold constFn at hg
  have h0 := Scheme.basicOpen_appLE π U ⊤ (fun _ _ => trivial)
    ((Scheme.ΓSpecIso (CommRingCat.of V)).inv a)
  have hg' : g ∈ U ⊓ π ⁻¹ᵁ ((Sp V).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of V)).inv a)) := by
    rw [← h0]
    exact hg
  have h2 : π g ∈ (Sp V).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of V)).inv a) := hg'.2
  have h3 := AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of V) a
  first
  | (rw [h3] at h2; exact h2)
  | (unfold Sp at h2; rw [h3] at h2; exact h2)
  | exact h3 ▸ h2
  | (unfold Sp at h2; done)
end GlobalTheory.SecLineGen
