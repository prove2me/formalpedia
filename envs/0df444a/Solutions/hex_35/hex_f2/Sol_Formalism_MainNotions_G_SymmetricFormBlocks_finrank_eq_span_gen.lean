-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.finrank_eq_span_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:34:36.477774+00:00
-- url     : https://prove2.me/submissions/f86a1be3-3834-4da6-a5a6-df680986289e

import Definitions.hex_3a.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundOfDualFamilies
import Definitions.hex_5a.hex_0f.Def_Lemmata_GeneralBFactLeftTerForm_Imports
import Definitions.hex_f0.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_FinrankEqSpanGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.CountingStatementReduction
variable {R K V : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (M : Submodule R V) :
    Module.finrank R M = Module.finrank K (Submodule.span K (M : Set V)) := by
  unfold Module.finrank
  rw [IsLocalization.rank_eq K (nonZeroDivisors R) le_rfl]
  rw [(IsLocalizedModule.rank_eq (nonZeroDivisors R) le_rfl (toSpanG (K := K) M)).symm]
end Formalism.MainNotions.G.SymmetricFormBlocks
