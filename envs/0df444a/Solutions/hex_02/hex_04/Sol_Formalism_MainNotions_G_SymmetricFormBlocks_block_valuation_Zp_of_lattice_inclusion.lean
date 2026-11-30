-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.block_valuation_Zp_of_lattice_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:58:34.066478+00:00
-- url     : https://prove2.me/submissions/b4dfdf00-6f94-4ac1-afde-20b1501310bf

import Definitions.hex_e3.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DegFactNeZero
import Definitions.hex_56.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockValuationZpOfLatticeInclusion
import Theorems.hex_97.hex_e0.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_le_expM
import Theorems.hex_96.hex_0f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_exists_expM
import Theorems.hex_3c.hex_7f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_gB_blockOK
import Theorems.hex_fc.hex_04.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_blkZ_gen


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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (hr : 1 ≤ X.r) (hLL : RestLL C0 CE1 CE2 X) (hV : RestVal C0 CE1 CE2 X) :
    BlockBoundIntegers C0 CE1 CE2 X := by
  intro aTop hT aPlus hP b hK D _
  obtain ⟨n, x, y, hx, hy, hxy, hsum⟩ := blkZ_gen X.p (r := X.r) (gB C0 CE1 CE2 X aTop aPlus b)
    (gB_blockOK C0 CE1 CE2 X aTop aPlus b) hr (expU X.p (r := X.r) (gB C0 CE1 CE2 X aTop aPlus b) (aBig X))
    (expM X.p (r := X.r) (gB C0 CE1 CE2 X aTop aPlus b)) (hLL aTop hT aPlus hP b hK)
    (fun l hl => le_expM X.p _ l hl) D
  refine ⟨n, x, y, _, hx, hy, hxy, ?_, hsum⟩
  intro z hz μ hμ
  obtain ⟨l, hl, hl'⟩ := exists_expM X.p (r := X.r) (gB C0 CE1 CE2 X aTop aPlus b)
  have h := hV aTop hT aPlus hP b hK l hl z hz μ hμ
  rw [← hl'] at h
  push_cast
  linarith
end Formalism.MainNotions.G.SymmetricFormBlocks
