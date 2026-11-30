-- Prove2me | solution 1 for GlobalTheory.PolVanishing.exactAt_of_affine_covers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:30:51.292884+00:00
-- url     : https://prove2.me/submissions/5c298006-6ce3-4583-b6aa-f1b56aeb738c

import Mathlib
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SerreVanishingCubeTotalComplexExactAtStatement
import Definitions.hex_98.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExactAtSectionCubeOfMulPullbackStatement
import Definitions.hex_50.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyEquivOfAffineCovers
import Definitions.hex_0a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SecCubeExactAtZeroAndOne
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_32.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLeNatCastNeZero
import Theorems.hex_86.hex_22.Thm_GlobalTheory_AbLaw_cechLB_homology_equiv_of_affine_covers
import Theorems.hex_ca.hex_20.Thm_GlobalTheory_AbLaw_secCube_exactAt_zero_and_one
import Theorems.hex_89.hex_fa.Thm_GlobalTheory_cechComplex_exactAt_succ_iff_cube
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
open GlobalTheory
open GlobalTheory GlobalTheory.PolVanishing
variable {X : Scheme.{0}} {L : LB X}
variable {R : Type} [CommRing R] {f : X ⟶ Spec (CommRingCat.of R)}
namespace GlobalTheory.PolVanishing
theorem _root_.solution [IsSeparated f] {M : LB X} (hM : M.IsLB)
    {κ : Type} [LinearOrder κ] [Fintype κ] {D : κ → X.Opens}
    {κ' : Type} [LinearOrder κ'] [Fintype κ'] {D' : κ' → X.Opens}
    (hD : ∀ i, IsAffineOpen (D i)) (hc : ⨆ i, D i = ⊤)
    (hD' : ∀ i, IsAffineOpen (D' i)) (hc' : ⨆ i, D' i = ⊤) {p : ℕ}
    (hp : (cubeComplex (secCube f M D)).ExactAt p) : (cubeComplex (secCube f M D')).ExactAt p := by
  match p with
  | 0 => exact (secCube_exactAt_zero_and_one R X f M κ' D' hc').1
  | 1 => exact (secCube_exactAt_zero_and_one R X f M κ' D' hc').2
  | p + 2 =>
    rw [← cechComplex_exactAt_succ_iff_cube, HomologicalComplex.exactAt_iff_isZero_homology,
      ModuleCat.isZero_iff_subsingleton] at hp ⊢
    obtain ⟨e⟩ := cechLB_homology_equiv_of_affine_covers R X f M κ D κ' D' hM inferInstance
      hD hc hD' hc' (p + 1)
    exact @Equiv.subsingleton _ _ e.symm.toEquiv hp
end GlobalTheory.PolVanishing
