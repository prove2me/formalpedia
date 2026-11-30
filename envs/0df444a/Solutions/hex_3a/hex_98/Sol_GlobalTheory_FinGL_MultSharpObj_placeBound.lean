-- Prove2me | solution 1 for GlobalTheory.FinGL.MultSharpObj.placeBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:57:23.732326+00:00
-- url     : https://prove2.me/submissions/8db0b8b5-beed-4276-809e-d2ed0afb1797

import Mathlib
import Definitions.hex_83.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultSharpOfPlaceBound
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ResidueLevelMultiplicity
import Definitions.hex_19.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNumBlockSetsMulGammaTwoSidedBounds
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicityParabolicInductStatement
import Definitions.hex_9f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceBound
import Theorems.hex_1e.hex_94.Thm_GlobalTheory_FinGL_sum_numBlockSets_mul_gamma_two_sided_bounds
import Theorems.hex_89.hex_1f.Thm_GlobalTheory_T_symmetricPositionCharMultiplicity_parabolicInduction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.MultSharpObj
open GlobalTheory.FinGL Formalism.L2.DIV
namespace GlobalTheory.FinGL.MultSharpObj
theorem _root_.solution : MultSharpPf.PlaceBound := by
  intro F _ _ ψ hψ r V _ _ _ b σ hσ ρ k hk hr hq
  rw [GlobalTheory.T.symmetricPositionCharMultiplicity_parabolicInduction F ψ hψ r V b σ hσ ρ k hr]
  exact sum_numBlockSets_mul_gamma_two_sided_bounds r k (Fintype.card F) b hk (by omega) hq Fintype.one_lt_card
end GlobalTheory.FinGL.MultSharpObj
