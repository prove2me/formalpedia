-- Prove2me | solution 1 for GlobalTheory.GLDuality.pad_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:49:21.403542+00:00
-- url     : https://prove2.me/submissions/c551322a-9f5c-4572-9eba-db83cfe295af

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroMapEqZeroOfWeightNe
import Definitions.hex_5f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntertwiningGlOfUnitary
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleDistinctUnitary
import Theorems.hex_ee.hex_28.Thm_GlobalTheory_GLDuality_pad_w_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open scoped DirectSum TensorProduct Kronecker Matrix
noncomputable section
open GlobalTheory GlobalTheory.GLDuality
namespace GlobalTheory.GLDuality
theorem _root_.solution {m N : ℕ} (h : m ≤ N) : Function.Injective (pad (m := m) N) := by
  intro a b e
  refine Subtype.ext (funext fun i => ?_)
  have h1 := pad_w_of_lt a (Fin.castLE h i) i.2
  have h2 := pad_w_of_lt b (Fin.castLE h i) i.2
  rw [e, h2] at h1
  exact_mod_cast h1.symm
end GlobalTheory.GLDuality
