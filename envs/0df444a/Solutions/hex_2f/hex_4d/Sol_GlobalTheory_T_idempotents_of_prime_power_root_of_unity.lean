-- Prove2me | solution 1 for GlobalTheory.T.idempotents_of_prime_power_root_of_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:32:08.104565+00:00
-- url     : https://prove2.me/submissions/10cc4696-e3e1-4082-82b9-44d596ee832b

import Mathlib
import Definitions.hex_9c.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnity
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_18.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsOfPrimePowerRootOfUnityStatement
import Theorems.hex_2d.hex_93.Thm_GlobalTheory_CompanionTheory_RootsLC_exists_idempotents_of_root_of_unity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), R.Val (l : A.U) → ∀ (n : ℕ) (ζ : OC l), IsPrimitiveRoot ζ (l ^ n) → ∀ z : A.U, z ^ l ^ n = 1 → ∃ e : ZMod (l ^ n) → A.A, (haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩; CompleteOrthogonalIdempotents e) ∧ ∀ c, A.sharp (e c) * (z - A.oC ζ ^ c.val) = 0 := by
  first | exact @GlobalTheory.CompanionTheory.RootsLC.exists_idempotents_of_root_of_unity | exact GlobalTheory.CompanionTheory.RootsLC.exists_idempotents_of_root_of_unity | (intros; apply GlobalTheory.CompanionTheory.RootsLC.exists_idempotents_of_root_of_unity <;> assumption)
end _root_.GlobalTheory.T
