-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.zK_cls_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:46:14.331938+00:00
-- url     : https://prove2.me/submissions/1dc2a289-0eae-4dea-b0e9-32ef793b8010

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicativeStatement
import Definitions.hex_4b.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdealStatement
import Definitions.hex_8a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosedStatement
import Definitions.hex_ea.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependentStatement
import Definitions.hex_4f.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLiftStatement
import Definitions.hex_d3.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupremumTwistingOpensEqTopStatement
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Theorems.hex_4f.hex_ae.Thm_GlobalTheory_T_cone_cocycle_class_independent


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace CrystallineSemistableComparison.Pb
theorem _root_.solution {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X} (Λ Λ' : CLiftK g D)
    (s : ℕ) (hs : ∀ c, (g.obj c).pdPow s = ⊥) (hz : CH.d _ 2 (zK Λ s) = 0) (hz' : CH.d _ 2 (zK Λ' s) = 0) :
    (CH.cx _).cls (zK Λ s) hz = (CH.cx _).cls (zK Λ' s) hz' := GlobalTheory.T.cone_cocycle_class_independent Λ Λ' s hs hz hz'
end CrystallineSemistableComparison.Pb
