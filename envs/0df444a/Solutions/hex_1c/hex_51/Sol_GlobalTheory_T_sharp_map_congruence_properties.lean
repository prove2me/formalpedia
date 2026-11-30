-- Prove2me | solution 1 for GlobalTheory.T.sharp_map_congruence_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:15:25.718628+00:00
-- url     : https://prove2.me/submissions/41b2f22c-7768-4a63-b104-e8ae6b0dc390

import Mathlib
import Definitions.hex_a1.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpMapCongruenceProperties
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpMapCongruencePropertiesStatement
import Theorems.hex_bd.hex_28.Thm_GlobalTheory_CompanionTheory_Untilt_sharp_congruences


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
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] (A : PAlg l), (∀ (a b : A.A) (n : ℕ), a - b ∈ Ideal.span {A.pi} → A.sharp (a ^ l ^ n) - A.sharp (b ^ l ^ n) ∈ Ideal.span {(l : A.U) ^ (n + 1)}) ∧ (∀ a b : A.A, A.sharp a - A.sharp b ∈ Ideal.span {(l : A.U)} ↔ a - b ∈ Ideal.span {A.pi}) ∧ ∀ e : A.A, IsIdempotentElem e → A.sharp (1 - e) = 1 - A.sharp e := by
  first | exact @GlobalTheory.CompanionTheory.Untilt.sharp_congruences | exact GlobalTheory.CompanionTheory.Untilt.sharp_congruences | (intros; apply GlobalTheory.CompanionTheory.Untilt.sharp_congruences <;> assumption)
end _root_.GlobalTheory.T
