-- Prove2me | solution 1 for GlobalTheory.Published.GrothendieckMessing.corr_crysToDR_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:16:56.049604+00:00
-- url     : https://prove2.me/submissions/2491216f-16f1-4553-a0d0-6feeebf26673

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_4b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CanonicalOfAbelianDeRham_c9016fb181591eb4
import Theorems.hex_be.hex_51.Thm_GlobalTheory_DeRham_GrpMor_pull_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open GlobalTheory.Published.GrothendieckMessing
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I}
  {π : R →+* R₀} {g g' : ℕ} {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {A A' B : Over (Sp R)} [GrpObj A] [GrpObj A'] [GrpObj B]
  {i : A₀.left ⟶ A.left} {i' : A₀.left ⟶ A'.left} {j : B₀.left ⟶ B.left}
namespace GlobalTheory.Published.GrothendieckMessing
theorem _root_.solution (hI : RingHom.ker π = I) (h : IsGrpPullback A₀ A (spMap π) i)
    (hs : Function.Surjective (liftMor κ h).pull) (d : Crys κ (spMap π) A₀) (y : HdR A₀) :
    (redMor h).Corr (crysToDR κ h d) y ↔ (crysRedMor κ hI A₀).Corr d y := by
  have e : ∀ c, (crysRedMor κ hI A₀).pull ((liftMor κ h).pull c) = (redMor h).pull c := fun c ↦
    GrpMor.pull_pull _ _ _ (fun _ ↦ rfl) (by simp) c
  refine ⟨fun H c ↦ ?_, fun H c ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := hs c
    rw [e]; exact H c
  · rw [← e]; exact H _
end GlobalTheory.Published.GrothendieckMessing
