-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OntoFirstChernCocycle.hq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:23:50.942518+00:00
-- url     : https://prove2.me/submissions/4cee0739-c427-4f84-bc9a-68dc33aad297

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_1b.hex_e4.Thm_GlobalTheory_CompanionTheory_ConeUnit_pt_of_hom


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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
variable {Cc : Type 1} [Category.{0} Cc] (g : Cc ⥤ Thick (smFun Y q))
variable {g} {D : E.LineData Y}
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
theorem _root_.solution (Λ : CLiftK g D) {c c' : Cc} (φ : c ⟶ c') : (qm (g.map φ) ≫ Λ.p c) ≫ D.f = Λ.p c' ≫ D.f := by
  rw [Category.assoc, Λ.hp, Λ.hp]
  exact pt_of_hom (g.map φ)
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle
