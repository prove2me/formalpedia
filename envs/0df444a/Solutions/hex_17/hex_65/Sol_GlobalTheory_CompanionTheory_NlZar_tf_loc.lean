-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.tf_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:08:25.152314+00:00
-- url     : https://prove2.me/submissions/f1d4b7d2-8929-4acd-b2ab-51218c6f25ac

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution {B : Type} [CommRing B] (a : B) (J : Ideal B) (l : ℕ) (hJ : ∀ x : B, (l : B) * x ∈ J → x ∈ J)
    (x : Localization.Away a) (hx : (l : Localization.Away a) * x ∈ J.map (algebraMap B (Localization.Away a))) :
    x ∈ J.map (algebraMap B (Localization.Away a)) := by
  obtain ⟨n, y, e⟩ := IsLocalization.Away.surj a x
  have hu : IsUnit (algebraMap B (Localization.Away a) a ^ n) :=
    (IsLocalization.Away.algebraMap_isUnit a).pow n
  have h1 : algebraMap B (Localization.Away a) ((l : B) * y) ∈ J.map (algebraMap B (Localization.Away a)) := by
    have e2 : algebraMap B (Localization.Away a) ((l : B) * y) =
        algebraMap B (Localization.Away a) a ^ n * ((l : Localization.Away a) * x) := by
      rw [map_mul, ← e, map_natCast]; ring
    rw [e2]
    exact Ideal.mul_mem_left _ _ hx
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers a) _ _ _).1 h1
  have h2 : a ^ k * y ∈ J := hJ _ (by
    have e3 : (l : B) * (a ^ k * y) = a ^ k * ((l : B) * y) := by ring
    rw [e3]; exact hk)
  have h3 : algebraMap B (Localization.Away a) (a ^ k * y) ∈ J.map (algebraMap B (Localization.Away a)) :=
    Ideal.mem_map_of_mem _ h2
  have hu2 : IsUnit (algebraMap B (Localization.Away a) a ^ k * algebraMap B (Localization.Away a) a ^ n) :=
    ((IsLocalization.Away.algebraMap_isUnit a).pow k).mul hu
  have e4 : algebraMap B (Localization.Away a) (a ^ k * y) =
      (algebraMap B (Localization.Away a) a ^ k * algebraMap B (Localization.Away a) a ^ n) * x := by
    rw [map_mul, map_pow, ← e]; ring
  rw [e4] at h3
  exact (Ideal.unit_mul_mem_iff_mem _ hu2).1 h3
end GlobalTheory.CompanionTheory.NlZar
