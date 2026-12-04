-- Prove2me | solution 1 for Formalism.L2.KerInert.RepRec.dataRec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:51:29.419485+00:00
-- url     : https://prove2.me/submissions/61b8850b-175d-4a3e-bf38-a88823093532

import Definitions.hex_e7.hex_99.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepRec
import Definitions.hex_b1.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepComb
import Definitions.hex_8b.hex_f6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDataRec
import Theorems.hex_4b.hex_7f.Thm_Formalism_L2_KerInert_RepRec_intOff_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepRec
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker
namespace Formalism.L2.KerInert.RepRec
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] (X : Formalism.MainNotions.FormalGroupSystem.Sys p) (D : D7) (cl : ℕ)
    (Ξ : ∀ j, X.Lt j → X.Lt (j + 1) → Formalism.L2.Col.HomE D.host.E ((X.Pj j).m + 1) ((X.Pj (j + 1)).m + 1) → ℂ) :
    DataRec X D cl Ξ ↔ ClAway p cl ∧ XiAway X D Ξ := by
  constructor
  · rintro ⟨S, ⟨hcl, hS⟩, hpS, hΞ⟩
    exact ⟨⟨hcl, fun hd => hpS (hS p hp.out hd)⟩, ⟨S, hpS, hΞ⟩⟩
  · rintro ⟨⟨hcl, hnd⟩, S₀, hp0, hΞ⟩
    refine ⟨S₀ ∪ cl.primeFactors,
      ⟨hcl, fun q hq hd => Finset.mem_union_right _ (Nat.mem_primeFactors.2 ⟨hq, hd, hcl.ne'⟩)⟩, ?_,
      fun j La La' y => intOff_mono Finset.subset_union_left (hΞ j La La' y)⟩
    rw [Finset.mem_union, not_or]
    exact ⟨hp0, fun h => hnd (Nat.dvd_of_mem_primeFactors h)⟩
end Formalism.L2.KerInert.RepRec
