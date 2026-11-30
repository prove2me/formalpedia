-- Prove2me | solution 1 for GlobalTheory.AlmostEt.qS_mem_levelAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:52:14.416292+00:00
-- url     : https://prove2.me/submissions/905b1c40-7962-448a-9310-77f93d085c5f

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_15.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatible
import Definitions.hex_f9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribedStatement
import Definitions.hex_0d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionZetaDerivationModIntegralClosure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt
open GlobalTheory.K5 Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.AlmostEt
theorem _root_.solution (T : Tower p Ω) (m : ℕ) : qS T m ∈ levelAlg T m :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton (qS T m)))
end GlobalTheory.AlmostEt
