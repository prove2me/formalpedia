-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.used_locN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:34:19.167279+00:00
-- url     : https://prove2.me/submissions/d58bf363-49e0-4fb0-b518-5f49ce0b8347

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_68.hex_51.Thm_GlobalTheory_CompanionTheory_NlZar_pdPow_locN
import Theorems.hex_17.hex_65.Thm_GlobalTheory_CompanionTheory_NlZar_tf_loc
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution {Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))} (hQ : Used Q₀) (T : Thick (nlFun γ p X q κ))
    (a : T.B) (h : Q₀ T) : Q₀ (locN T a) := by
  rcases hQ with ⟨-, l, s, rfl⟩ | ⟨-, rfl | rfl⟩
  · refine ⟨by rw [pdPow_locN, h.1, Ideal.map_bot], fun r x hx => ?_⟩
    rw [pdPow_locN] at hx ⊢
    exact tf_loc a _ l (h.2 r) x hx
  · trivial
  · change ((algebraMap T.B (Localization.Away a)).comp T.i).Flat
    have h1 : (algebraMap T.B (Localization.Away a)).Flat :=
      (RingHom.flat_algebraMap_iff).2 (IsLocalization.flat (Localization.Away a) (Submonoid.powers a))
    exact RingHom.Flat.comp h h1
end GlobalTheory.CompanionTheory.NlZar
