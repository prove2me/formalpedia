-- Prove2me | solution 1 for GlobalTheory.FdegRowsBound.facProd_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:46:49.38306+00:00
-- url     : https://prove2.me/submissions/1dfceffc-748c-43af-be25-6009ef03b114

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_30.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FdegHCRowsMulSuperfactorialLeVandermonde

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
open GlobalTheory GlobalTheory.FdegRowsBound
open Finset
namespace GlobalTheory.FdegRowsBound
theorem _root_.solution (n : ℕ) : 0 < Formalism.MainNotions.StandardLattice.facProd n := by
  unfold Formalism.MainNotions.StandardLattice.facProd
  exact Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos i
end GlobalTheory.FdegRowsBound
