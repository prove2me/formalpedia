-- Prove2me | solution 1 for PositivityTheory.KB.PsiBlockMatrix.cyc_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:17:10.718509+00:00
-- url     : https://prove2.me/submissions/d8989071-6107-418f-9c6f-24a9ba1e182b

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
import Definitions.hex_c6.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_PrimPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB
open PositivityTheory.KB.PsiBlockMatrix
variable {G H : Type} [Group G] [Group H]
namespace PositivityTheory.KB.PsiBlockMatrix
theorem _root_.solution (hC : SChain) (f : G →* H) {k : ℕ} {w : Chn G (k + 1)} (hw : IsCyc w) :
    IsCyc (cmap f (k + 1) w) := by
  unfold IsCyc at *
  rw [hC.2.1 G H f k w, hw, map_zero]
end PositivityTheory.KB.PsiBlockMatrix
