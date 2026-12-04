-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.nat_of_Sp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:17:21.000906+00:00
-- url     : https://prove2.me/submissions/f3fd7146-3ad5-411f-af5d-dee016821217

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
variable {K : Type*} [Field K] [NumberField K]
attribute [local instance] spanPrime
namespace Formalism.L2.KerInert.FrLocB
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {t : 𝓞 K} (ht : t ∈ Sp K p) :
    ∃ s : ℕ, Nat.Coprime s p ∧ ∃ u : 𝓞 K, (s : 𝓞 K) = u * t := by
  obtain ⟨x, hx, rfl⟩ := ht
  refine ⟨x.natAbs, ?_, ?_⟩
  · refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr fun h => hx ?_)
    exact Ideal.mem_span_singleton.mpr (Int.ofNat_dvd_left.mpr h)
  · have hc : ((x.natAbs : ℕ) : 𝓞 K) = ((x.natAbs : ℤ) : 𝓞 K) := (Int.cast_natCast _).symm
    rcases Int.natAbs_eq x with h | h
    · refine ⟨1, ?_⟩
      rw [one_mul, algebraMap_int_eq, eq_intCast, hc, ← h]
    · refine ⟨-1, ?_⟩
      rw [algebraMap_int_eq, eq_intCast, hc, neg_one_mul, ← Int.cast_neg, ← neg_eq_iff_eq_neg.mpr h]
end Formalism.L2.KerInert.FrLocB
