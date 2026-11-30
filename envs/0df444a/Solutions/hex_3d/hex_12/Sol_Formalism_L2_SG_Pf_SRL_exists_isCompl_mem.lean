-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SRL.exists_isCompl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:46:38.872037+00:00
-- url     : https://prove2.me/submissions/7d83d9d0-f0e6-4e56-818b-046c6e13da14

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
namespace Formalism.L2.SG.Pf.SRL
theorem _root_.solution {U : Submodule k V} {e : V} (h : Disjoint U (k ∙ e)) :
    ∃ C : Submodule k V, IsCompl U C ∧ e ∈ C := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (U ⊔ k ∙ e)
  refine ⟨k ∙ e ⊔ W, ⟨h.disjoint_sup_right_of_disjoint_sup_left hW.disjoint, ?_⟩,
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self e)⟩
  rw [codisjoint_iff, ← sup_assoc]
  exact hW.sup_eq_top
end Formalism.L2.SG.Pf.SRL
