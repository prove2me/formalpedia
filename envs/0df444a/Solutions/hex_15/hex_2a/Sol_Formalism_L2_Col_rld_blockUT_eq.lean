-- Prove2me | solution 1 for Formalism.L2.Col.rld_blockUT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:46:22.721648+00:00
-- url     : https://prove2.me/submissions/889e46a2-a998-432a-8003-c610cfef1ec0

import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Theorems.hex_d6.hex_9b.Thm_Formalism_L2_Col_rld_coarse_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
variable {κ : Type} [CommRing κ] {n r : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {t s : ℕ} (ht : 0 < t) (hn : n = r + s * t) :
    blockUT n κ r (List.replicate s t) = Formalism.L2.DIV.blockTri (Formalism.L2.DIV.blkOf r t) := by
  ext M
  show (M : Matrix (Fin n) (Fin n) κ).BlockTriangular (fun i => coarse r (List.replicate s t) i.val) ↔
    (M : Matrix (Fin n) (Fin n) κ).BlockTriangular (Formalism.L2.DIV.blkOf r t)
  rw [rld_coarse_eq ht hn]
end Formalism.L2.Col
