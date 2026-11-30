-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal___fixed_536e04aa5937
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:21:37.989808+00:00
-- url     : https://prove2.me/submissions/01509136-eafa-4cc3-8bd7-c378d1ff472c

import Mathlib
import Definitions.hex_4e.hex_d9.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalQ0
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Theorems.hex_ce.hex_51.Thm_P2M_Formalism_L2_LocGap_Gal___coe_acd9be1abac4
import Theorems.hex_8e.hex_4c.Thm_Formalism_L2_LocGap_Gal_mem_bot_of_FrobQ_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution (K : FinExt l) (x : ↥(K0 K)) (h : σ K x = x) :
    ∃ a : ℚ_[l], algebraMap ℚ_[l] ↥(K0 K) a = x := by
  have h1 : FrobQ l (x : Om l) = x := by rw [← σ_coe, h]
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (mem_bot_of_FrobQ_fixed (unramified_subfield_le_maxUnramified K x.2) h1)
  exact ⟨a, Subtype.ext ha⟩
end Formalism.L2.LocGap.Gal
