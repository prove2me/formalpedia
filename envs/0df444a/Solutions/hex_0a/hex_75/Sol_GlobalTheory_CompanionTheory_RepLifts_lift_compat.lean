-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RepLifts.lift_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:05:10.144314+00:00
-- url     : https://prove2.me/submissions/997497c0-54bd-495f-b1b4-49ecac75d301

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_05.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDOneZero
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_9d.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitLogRepresentativeCompat
import Theorems.hex_d7.hex_69.Thm_GlobalTheory_CompanionTheory_GrForm_ev_nat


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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepLifts
open GlobalTheory.CompanionTheory.CupRep
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {Q : ObjectProperty (Thick (smFun X q))}
namespace GlobalTheory.CompanionTheory.RepLifts
theorem _root_.solution {V : X.Opens} (hQ : ∀ T, Q T → InU V T) (g : Γ(X, V)) (ĝ : ∀ T : Q.FullSubcategory, T.obj.B)
    (hĝ : ∀ T : Q.FullSubcategory, Ideal.Quotient.mk T.obj.J (ĝ T) = ev T.obj (hQ _ T.property) g)
    (T T' : Q.FullSubcategory) (f : T ⟶ T') : ĝ T' - f.hom.φ (ĝ T) ∈ T'.obj.J := by
  refine Ideal.Quotient.eq.1 ?_
  rw [hĝ T', GlobalTheory.CompanionTheory.GrForm.ev_nat f.hom (hQ _ T.property) (hQ _ T'.property) g, ← hĝ T]
  rfl
end GlobalTheory.CompanionTheory.RepLifts
