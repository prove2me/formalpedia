-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinOverO.tau_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:05:57.721887+00:00
-- url     : https://prove2.me/submissions/426fbc42-428c-4c65-afc8-8cdbc7eaad5e

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_d9.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClassStatement
import Definitions.hex_d6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StableFamilyPropertiesStatement
import Definitions.hex_94.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapOAffine
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinOverO
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
variable (a c b : IdF A) (hbc : ∀ T, b.S T ≤ c.S T) (hca : ∀ T, c.S T ≤ a.S T)
namespace GlobalTheory.CompanionTheory.FinOverO
theorem _root_.solution (T : C) (x y : (sq c b).obj T)
    (h : (sqLe (a := c) (b := b) (a' := a) (b' := b) hca (fun _ => le_rfl)).τ T x =
      (sqLe (a := c) (b := b) (a' := a) (b' := b) hca (fun _ => le_rfl)).τ T y) : x = y := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h1 : Ideal.Quotient.mk (b.S T) x = Ideal.Quotient.mk (b.S T) y :=
    congrArg (fun z => (show sqM a b T from z).1) h
  exact Subtype.ext h1
end GlobalTheory.CompanionTheory.FinOverO
