-- Prove2me | solution 1 for GlobalTheory.LvT.WtSign.wtSigns_of_sizeBm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:27:36.721099+00:00
-- url     : https://prove2.me/submissions/9606f584-b63a-4772-98e0-3db1b123662d

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
import Definitions.hex_a8.hex_db.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EventuallyThickCardLeCyclicOrder
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_d1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EFirstGeOfULastNonpos
import Theorems.hex_c4.hex_a1.Thm_GlobalTheory_LvT_WtSign_eFirst_ge_of_b_le
import Theorems.hex_51.hex_1a.Thm_GlobalTheory_LvT_WtSign_uLast_le
import Theorems.hex_4b.hex_3d.Thm_GlobalTheory_LvT_WtSign_wtSigns_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (tops)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.WtSign
variable {D : D7} {u : D.what₂.Word}
theorem solution (L : SizeData₂ D) (h : Formalism.MainNotions.SizeBm L) (X : Ch D u) : TwColumn.WtSigns X := by
  exact (wtSigns_iff X).2 ⟨uLast_le L, fun τ => eFirst_ge_of_b_le _ (by exact_mod_cast h τ (m_pos _))⟩
