-- Prove2me | solution 1 for GlobalTheory.FormalAlg.Charts.projective_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:13.985881+00:00
-- url     : https://prove2.me/submissions/f875783a-ce85-485a-b5f2-d40d9dd7abe7

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ProjectiveNotIsUnit
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.FormalAlg
variable {R : Type} [CommRing R] {I : Ideal R}
  {Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
  {β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left} {n : ℕ}
open GlobalTheory.ProjSpace
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
attribute [local instance] ProjSpace.algebraSections
namespace GlobalTheory.FormalAlg
namespace Charts
theorem _root_.solution (R : Type) [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) (e : ℕ) :
    ¬ IsUnit ((Charts.projective R I 1).ρ e 0 1) := by
  have hne : I ^ (e + 1) ≠ ⊤ := by
    intro h
    apply hI
    rw [eq_top_iff, ← h]
    exact Ideal.pow_le_self (Nat.succ_ne_zero e)
  have : Nontrivial (R ⧸ I ^ (e + 1)) := Ideal.Quotient.nontrivial_iff.mpr hne
  intro hu

  have hr : IsUnit (chartAlgEquiv (R ⧸ I ^ (e + 1)) 1 0 (MvPolynomial.X ⟨1, by decide⟩)) := by
    rw [chartAlgEquiv_X]
    exact hu
  have hu' := (hr.map (chartAlgEquiv (R ⧸ I ^ (e + 1)) 1 0).symm).map
    (MvPolynomial.eval fun _ => (0 : R ⧸ I ^ (e + 1)))
  rw [AlgEquiv.symm_apply_apply, MvPolynomial.eval_X] at hu'
  exact not_isUnit_zero hu'
end Charts
end GlobalTheory.FormalAlg
