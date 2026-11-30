-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.win_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:41:50.925685+00:00
-- url     : https://prove2.me/submissions/13f4700b-b5f7-454c-9822-accf99b6f9c3

import Definitions.hex_3a.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_KappaZeroNonneg
import Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (aTop : Fin X.s → ℕ) (hT : aTop ∈ Fintype.piFinset (fun _ : Fin X.s => X.winA)) (i : Fin X.s) :
    (X.L.a : ℝ) ≤ aTop i := by
  have := (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hT i)).1
  exact_mod_cast this
end Formalism.MainNotions.G.SymmetricFormBlocks
