-- Prove2me | solution 1 for Formalism.L2.Col.zeroExtension_mem_R1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:40.492192+00:00
-- url     : https://prove2.me/submissions/5f5de4cb-abf9-4cba-89d7-01fd1f86c337

import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Theorems.hex_f5.hex_2f.Thm_Formalism_L2_Col_twZrExt_apply
import Theorems.hex_08.hex_1a.Thm_Formalism_L2_Col_twZrExt_inv_apply
import Theorems.hex_5d.hex_98.Thm_Formalism_L2_Col_twZrMap_R1cond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {k : Type} [Field k] {n c : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (g : (Fin n → k) ≃ₗ[k] (Fin n → k)) : twZrExt (c := c) g ∈ Loc.R1 k n c :=
  ⟨twZrMap_R1cond _ _ (twZrExt_apply g), twZrMap_R1cond _ _ (twZrExt_inv_apply g)⟩
end Formalism.L2.Col
