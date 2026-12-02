-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZcls.mul_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:41:39.227431+00:00
-- url     : https://prove2.me/submissions/068d96e7-8e5a-4d79-b636-adca915ae284

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZcls
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
namespace GlobalTheory.CompanionTheory.ConeZcls
theorem _root_.solution (T : Thick (smFun X q)) (a b : T.Bˣ) (ha : (a : T.B) - 1 ∈ T.J) (hb : (b : T.B) - 1 ∈ T.J) :
    ((a * b : T.Bˣ) : T.B) - 1 ∈ T.J := by
  have : ((a * b : T.Bˣ) : T.B) - 1 = (a : T.B) * ((b : T.B) - 1) + ((a : T.B) - 1) := by
    rw [Units.val_mul]; ring
  rw [this]
  exact T.J.add_mem (T.J.mul_mem_left _ hb) ha
end GlobalTheory.CompanionTheory.ConeZcls
