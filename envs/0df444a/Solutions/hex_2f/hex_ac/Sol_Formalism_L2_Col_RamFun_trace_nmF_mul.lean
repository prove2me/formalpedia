-- Prove2me | solution 1 for Formalism.L2.Col.RamFun.trace_nmF_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:54:46.956257+00:00
-- url     : https://prove2.me/submissions/603fe7af-ef10-4163-ae95-a36e020cda36

import Mathlib
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Theorems.hex_48.hex_02.Thm_Formalism_L2_Col_RamFun_trl_one
import Theorems.hex_eb.hex_60.Thm_Formalism_L2_Col_RamFun_trace_mul_offAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.Col.RamFun
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {G : ι → Type} [∀ i, CommGroup (G i)]
  [∀ i, Fintype (G i)] {M : Type} [AddCommGroup M] [Module K M]
variable [FiniteDimensional K M]
namespace Formalism.L2.Col.RamFun
theorem _root_.solution {i : ι} {x : Module.End K ((∀ i, G i) → M)} (hx : x ∈ offAlg K G M i) :
    LinearMap.trace K _ (nmF K M i * x) = LinearMap.trace K _ x := by
  show LinearMap.trace K _ ((∑ g : G i, trl K M (Pi.mulSingle i g)) * x) = _
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single (1 : G i)]
  · rw [Pi.mulSingle_one, trl_one, one_mul]
  · intro g _ hg
    exact trace_mul_offAlg hg hx
  · intro h
    exact absurd (Finset.mem_univ _) h
end Formalism.L2.Col.RamFun
