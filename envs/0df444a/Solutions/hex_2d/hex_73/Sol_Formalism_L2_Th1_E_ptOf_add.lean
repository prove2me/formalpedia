-- Prove2me | solution 1 for Formalism.L2.Th1.E.ptOf_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:01:15.591423+00:00
-- url     : https://prove2.me/submissions/29906bbe-fc22-4c86-b508-34b800a2d17a

import Definitions.hex_dc.hex_5a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementA
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_e6.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ExistsFinitePartOneIdeleSplitCongruenceQuotient
import Theorems.hex_b3.hex_23.Thm_Formalism_L2_Th1_E_AddThm_exists_finite_part_one_idele_split_congruence_quotient
import Theorems.hex_4e.hex_c0.Thm_Formalism_L2_Th1_E_ptOf_lattice
import Theorems.hex_59.hex_1f.Thm_Formalism_L2_Th1_E_ptOf_add_lattice
import Theorems.hex_7c.hex_be.Thm_Formalism_L2_Th1_E_ptOf_neg
import Theorems.hex_68.hex_ff.Thm_Formalism_L2_Th1_E_ptOf_add_generic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])
variable [DecidableEq ℂ_[l]]
namespace Formalism.L2.Th1.E
theorem _root_.solution (s t : ℂ) : ptOf l L ι (s + t) = ptOf l L ι s + ptOf l L ι t := by
  by_cases hs : s ∈ L.lattice
  · rw [add_comm s t, ptOf_add_lattice l L ι t s hs, ptOf_lattice l L ι s hs, zero_add]
  by_cases ht : t ∈ L.lattice
  · rw [ptOf_add_lattice l L ι s t ht, ptOf_lattice l L ι t ht, add_zero]
  by_cases hp : s + t ∈ L.lattice
  · have h : ptOf l L ι t = -ptOf l L ι s := by
      rw [← ptOf_neg, ← ptOf_add_lattice l L ι (-s) (s + t) hp]
      congr 1
      ring
    rw [ptOf_lattice l L ι _ hp, h, add_neg_cancel]
  by_cases hm : s - t ∈ L.lattice
  · have h1 : ptOf l L ι s = ptOf l L ι t := by
      rw [← ptOf_add_lattice l L ι t (s - t) hm]
      congr 1
      ring
    have h2 : ptOf l L ι (s + t) = ptOf l L ι (t + t) := by
      rw [← ptOf_add_lattice l L ι (t + t) (s - t) hm]
      congr 1
      ring
    have htt : t + t ∉ L.lattice := fun h => hp (by
      have := L.lattice.add_mem h hm
      convert this using 1
      ring)
    obtain ⟨u, hu2, hup, hum⟩ := AddThm.exists_finite_part_one_idele_split_congruence_quotient L t
    have hu : u ∉ L.lattice := fun h => hu2 (by
      rw [two_mul]
      exact L.lattice.add_mem h h)
    have hu' : -u ∉ L.lattice := fun h => hu (by simpa using L.lattice.neg_mem h)
    have a1 : ptOf l L ι ((t + u) + (t - u)) = ptOf l L ι (t + u) + ptOf l L ι (t - u) :=
      ptOf_add_generic l L ι _ _ hup hum (by convert htt using 2; ring) (by convert hu2 using 2; ring)
    have a2 : ptOf l L ι (t + u) = ptOf l L ι t + ptOf l L ι u :=
      ptOf_add_generic l L ι _ _ ht hu hup hum
    have a3 : ptOf l L ι (t + -u) = ptOf l L ι t + ptOf l L ι (-u) :=
      ptOf_add_generic l L ι _ _ ht hu' (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add])
    rw [h2, h1]
    have e : t + t = (t + u) + (t - u) := by ring
    rw [e, a1, a2, sub_eq_add_neg, a3, ptOf_neg]
    abel
  exact ptOf_add_generic l L ι s t hs ht hp hm
end Formalism.L2.Th1.E
