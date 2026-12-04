-- Prove2me | solution 1 for GlobalTheory.Mem.R3.tup_ixOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:57:23.839732+00:00
-- url     : https://prove2.me/submissions/8fff438d-3417-41c8-bc08-7961e1b032b3

import Mathlib
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_24.hex_e6.Def_Formalism_LocalToGlobal_Columns_GoodXgE
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Theorems.hex_ce.hex_92.Thm_GlobalTheory_Mem_R3_ixOf_eq
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR.Links GlobalTheory.Mem.Col2
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
variable {B : Base} {px : PreX B.toPre} (I : ColIn B px)
namespace GlobalTheory.Mem.R3
theorem _root_.solution {U : Set I.ι} (t : TupU I U) : I.tup (ixOf I U t) = t.1 := by
  have h : ∃ a, I.tup a = t.1 := by
    rcases t.2 with h | h
    · exact ⟨I.mu0, I.trueColumn_tuple_trivial_eq_one.trans h.symm⟩
    · obtain ⟨a, -, e⟩ := (mem_tuOf I).1 h
      exact ⟨a, e⟩
  obtain ⟨a, ha⟩ := h
  rw [ixOf_eq I ha, ha]
end GlobalTheory.Mem.R3
