-- Prove2me | solution 1 for GlobalTheory.T.frobenius_power_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:07:39.156651+00:00
-- url     : https://prove2.me/submissions/513a610b-5f5e-4552-a745-77d1994a8ad0

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbedding
import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_23.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowerEmbeddingStatement
import Theorems.hex_aa.hex_c0.Thm_GlobalTheory_FrobEmb_phiPow_one_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (p : ℕ) [Fact p.Prime], UnramE D p → ∀ τ : Emb D p, phiPow D 1 τ = τ.comp (D.host.sigmaOf (frobG D p) : D.host.E →+* D.host.E) := by
  first | exact @GlobalTheory.FrobEmb.phiPow_one_eq | exact GlobalTheory.FrobEmb.phiPow_one_eq | (intros; apply GlobalTheory.FrobEmb.phiPow_one_eq <;> assumption)
end _root_.GlobalTheory.T
