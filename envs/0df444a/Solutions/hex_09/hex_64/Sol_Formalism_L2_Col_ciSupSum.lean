-- Prove2me | solution 1 for Formalism.L2.Col.ciSupSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:29:17.725315+00:00
-- url     : https://prove2.me/submissions/c0b44409-4887-4387-90e5-9779335643e7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
namespace Formalism.L2.Col
theorem _root_.solution {κ : Type} [CommRing κ] {n a : ℕ} {S : Finset ℕ} (M : Matrix (Fin n) (Fin n) κ) :
    supSum a S M = ∑ i ∈ Finset.range n,
      if h : i + 1 < n ∧ i + 1 < a ∧ i ∈ S then M ⟨i, by omega⟩ ⟨i + 1, h.1⟩ else 0 := by
  unfold supSum
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i + 1 < n ∧ i + 1 < a ∧ i ∈ S then M ⟨i, by omega⟩ ⟨i + 1, h.1⟩ else 0) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.1 + 1 < n ∧ i.1 + 1 < a ∧ i.1 ∈ S
  · rw [dif_pos h, Finset.sum_eq_single (⟨i.1 + 1, h.1⟩ : Fin n)]
    · rw [if_pos ⟨rfl, h.2.1, h.2.2⟩]
    · intro j _ hj
      rw [if_neg]
      intro hc
      exact hj (Fin.ext hc.1.symm)
    · intro hc
      exact absurd (Finset.mem_univ _) hc
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]
    rintro ⟨h1, h2, h3⟩
    exact h ⟨by rw [h1]; exact j.2, by rw [h1]; exact h2, h3⟩
end Formalism.L2.Col
