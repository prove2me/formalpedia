-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.GenPf.card_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:31:55.554328+00:00
-- url     : https://prove2.me/submissions/5dad5ee5-dabc-4f46-b124-922d182d2d6b

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Theorems.hex_e4.hex_88.Thm_Formalism_MainNotions_N_Ln34_GenPf_natCard_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.GenPf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.GenPf
theorem _root_.solution (K LL : FinExt l) (hg : Good K 1 LL) [Fintype (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)] :
    Fintype.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) =
      finrank ℚ_[l] ↥(K0 K) * finrank ↥(K0 K) ↥K.1 := by
  rw [Fintype.card_eq_nat_card, natCard_emb K LL hg, Module.finrank_mul_finrank]
end Formalism.MainNotions.N.Ln34.GenPf
