-- Prove2me | solution 1 for Formalism.L2.Col.hfs_detTwK_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:33:53.434149+00:00
-- url     : https://prove2.me/submissions/b6bbc2f5-f803-41cd-bd36-56e3243b9d37

import Mathlib
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_c4.hex_e3.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSSplit
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
import Definitions.hex_f3.hex_89.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSCoef
import Theorems.hex_3e.hex_3e.Thm_Formalism_L2_Col_hfs_detPow_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {K L : Type} [Field K] [Field L] (ι : K →+* L) {σ : Type} [Fintype σ] {n : ℕ} (lam : σ → DomWeight n)
namespace Formalism.L2.Col
theorem _root_.solution (g : σ → GL (Fin n) K) : detTwK lam (fun τ => Formalism.UG.bc ι (g τ)) = ι (detTwK lam g) := by
  unfold detTwK
  rw [map_prod]
  exact Finset.prod_congr rfl fun τ _ => hfs_detPow_bc ι (g τ) _
end Formalism.L2.Col
