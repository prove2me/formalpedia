-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_Br_rSym_le_N__ba9f46d63ec8
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:33:56.750969+00:00
-- url     : https://prove2.me/submissions/304e5d98-a1c4-4bb4-943a-8c8972309ebf

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
import Theorems.hex_d7.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_Br_rSym_le_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i}
theorem solution (R : Ranks) : rSym R.k (rSD R) ≤ R.N R.m - 1 := by
  exact le_trans (Nat.le_add_right _ _) (rSym_le_N R)
