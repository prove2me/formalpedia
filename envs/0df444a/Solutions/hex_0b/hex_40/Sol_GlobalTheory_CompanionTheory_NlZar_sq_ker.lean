-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NlZar.sq_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:34:16.425732+00:00
-- url     : https://prove2.me/submissions/eadf97ee-de60-4c62-8b34-27abb49cc2fb

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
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
universe w v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.NlZar
theorem _root_.solution (a b : IdF A) {T' L : C} (l : T' ⟶ L) (d : A.obj T')
    (h : ∀ x, (A.map l).hom x ∈ b.S L → ∃ n : ℕ, d ^ n * x ∈ b.S T')
    (x : (sq a b).obj T') (hx : ((sq a b).map l).hom x = 0) :
    ∃ n : ℕ, (sqAct a b).ρ T' (d ^ n) x = 0 := by
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h0 : Ideal.Quotient.mk (b.S L) ((A.map l).hom y) = 0 := congrArg Subtype.val hx
  obtain ⟨n, hn⟩ := h y (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  refine ⟨n, Subtype.ext ?_⟩
  change Ideal.Quotient.mk _ (d ^ n) * Ideal.Quotient.mk _ y = 0
  rw [← map_mul]
  exact Ideal.Quotient.eq_zero_iff_mem.2 hn
end GlobalTheory.CompanionTheory.NlZar
