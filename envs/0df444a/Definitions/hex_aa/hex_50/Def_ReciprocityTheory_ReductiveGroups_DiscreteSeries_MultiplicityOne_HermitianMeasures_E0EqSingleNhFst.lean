-- Prove2me | Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:57:54.144056+00:00
-- url     : https://prove2.me/theorems/aa50e8fe-14f6-55b8-98b3-0f2c69db0e21
-- title:
--   E0 Eq Single Nh Fst
-- statement:
--   Definitions and structural lemmas for E0 Eq Single Nh Fst, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/MultiplicityOne/HermitianMeasures/E0EqSingleNhFst.lean

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
section NHeisAux
variable (k r' : ℕ)
def nhLst : Fin (2 * (1 + r') + k + 1) := ⟨2 * (1 + r') + k, by omega⟩
def nhFst : Fin (2 * (1 + r') + k + 1) := ⟨0, by omega⟩
def nhSh (i : Fin (2 * r' + k + 1)) : Fin (2 * (1 + r') + k + 1) := ⟨i.val + 1, by omega⟩
def nhF : (Fin (2 * r' + k + 1) × Fin (2 * r' + k + 1)) ⊕ Option (Fin (2 * r' + k + 1)) →
    Fin (2 * (1 + r') + k + 1) × Fin (2 * (1 + r') + k + 1)
  | Sum.inl ij => (nhSh k r' ij.1, nhSh k r' ij.2)
  | Sum.inr (some i) => (nhSh k r' i, nhLst k r')
  | Sum.inr none => (nhFst k r', nhLst k r')
end NHeisAux
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A


