-- Prove2me | Definitions.hex_44.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JTransMB
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JTransMB
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T05:23:17.281495+00:00
-- url     : https://prove2.me/theorems/442496ad-2282-4391-9e6c-ae0428965a02
-- title:
--   JTrans MB
-- statement:
--   Definitions and structural lemmas for JTrans MB, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/JTransMB.lean

import Definitions.hex_b3.hex_f5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvGroupA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace TransM
variable {k r : ℕ}
def pK (k r : ℕ) (i : Fin (2 * r + k + 1)) : Prop := r ≤ i.val ∧ i.val < r + k
instance (k r : ℕ) : DecidablePred (pK k r) := fun i => inferInstanceAs (Decidable (r ≤ i.val ∧ i.val < r + k))
def Qm (a : Matrix {i // pK k r i} {i // pK k r i} ℂ) (b : Matrix {i // ¬ pK k r i} {i // ¬ pK k r i} ℂ) :
    Mat k r :=
  Matrix.reindex (Equiv.sumCompl (pK k r)) (Equiv.sumCompl (pK k r)) (fromBlocks a 0 0 b)
end TransM
end ReciprocityTheory.ChartRestriction.DS.Mult1


