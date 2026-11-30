-- Prove2me | solution 1 for PositivityTheory.KB.PsiBlockMatrix.prim_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:22:11.369136+00:00
-- url     : https://prove2.me/submissions/7f494f81-6a7a-4f2c-9c16-9e39e93b6899

import Definitions.hex_09.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBridgeAlt
import Definitions.hex_b2.hex_10.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_GlobalTheory
import Definitions.hex_c6.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PrimitiveSubmatrices_PrimPush
import Theorems.hex_b6.hex_e7.Thm_PositivityTheory_KB_PsiBlockMatrix_bd_map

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
theorem _root_.solution (hC : SChain) (φ : G × G →* H) {k : ℕ} {z : Chn G (k + 1)} (hz : IsPrim z) :
    IsBd (cmap (φ.comp ((MonoidHom.id G).prod (MonoidHom.id G))) (k + 1) z -
      cmap (φ.comp (MonoidHom.inl G G)) (k + 1) z - cmap (φ.comp (MonoidHom.inr G G)) (k + 1) z) := by
  have e := fun f : G →* G × G => hC.2.2.1 G (G × G) H f φ (k + 1) z
  rw [e, e, e, ← map_sub, ← map_sub]
  exact bd_map hC φ hz
end PositivityTheory.KB.PsiBlockMatrix
