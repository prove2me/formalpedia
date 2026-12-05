-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts.res_mu
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:25:04.876134+00:00
-- url     : https://prove2.me/submissions/f8ff82c8-3929-466d-874f-8e4f23b5a4fb

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_46.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LogarithmicDerivatives_CrystallineFirstChernExistsUnique
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_5f.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniqueIsFirstChernTorsionFree
import Definitions.hex_a3.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FirstChernPullback
import Definitions.hex_2f.hex_0d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompat
import Theorems.hex_b4.hex_bb.Thm_CrystallineSemistableComparison_HT_FirstChernHodgeTateFacts_id_q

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
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb GlobalTheory.CompanionTheory
open CrystallineSemistableComparison.HT.FirstChernHodgeTateFacts
variable {O A K B : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing K] [CommRing B] [Algebra K B] {I : Ideal A}
  {γ : DividedPowers I} {IB : Ideal B} {γB : DividedPowers IB} {X X' : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}
  {q' : X' ⟶ Spec (CommRingCat.of K)} {ι : A →+* B} (m : NMor γ q (κA O I) γB q' (κA K IB) ι) {l s : ℕ}
  (hm : ∀ T, TS γB q' 1 s {⊤} T → TS γ q l s {⊤} ((m.mor 0).obj T)) (D : E.LineData X)
variable {t : B} (ht : t ∈ IB)
theorem solution (𝒱 : Set X'.Opens) (a r j : ℕ) (y : Hdg q' a j) :
    resG 𝒱 r j (muG γB q' (TS γB q' 1 s {⊤}) ht a r j y) =
      (muM' ht (TS γB q' 1 s 𝒱) a r).pull j ((CH.Mor.restrict (grT (smFun X' q') a) (kS γB q' (TS γB q' 1 s 𝒱)).G).pull j y) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun t => Subtype.ext (id_q _ _ _)))
