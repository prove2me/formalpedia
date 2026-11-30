-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerMassQuotient.card_stab_of_orbitRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:55.142959+00:00
-- url     : https://prove2.me/submissions/19466f49-965a-45ad-b2ee-817dd11bfbc2

import Mathlib
import Definitions.hex_1d.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabilizerMassQuotient
import Theorems.hex_e9.hex_5a.Thm_Formalism_L2_SG_Pf_StabilizerMassQuotient_card_stab_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerMassQuotient
variable (Γ : Type*) [Group Γ]
variable {Γ}
namespace Formalism.L2.SG.Pf.StabilizerMassQuotient
theorem _root_.solution {A : Type*} [MulAction Γ A] {a a' : A} (h : MulAction.orbitRel Γ A a' a) :
    Nat.card (MulAction.stabilizer Γ a') = Nat.card (MulAction.stabilizer Γ a) := by
  first
  | (obtain ⟨g, rfl⟩ := h; exact card_stab_smul g a)
  | (obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h);
      exact card_stab_smul g a)
end Formalism.L2.SG.Pf.StabilizerMassQuotient
