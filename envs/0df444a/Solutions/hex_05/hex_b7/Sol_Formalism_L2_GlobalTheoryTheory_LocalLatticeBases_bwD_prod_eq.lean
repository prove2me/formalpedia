-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwD_prod_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:56:38.101653+00:00
-- url     : https://prove2.me/submissions/9ddb2358-cd9d-4e50-b0e2-8dab5e978ff3

import Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions NumberField
variable (O : Subring ℂ)
variable {O} {r : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {ι : Type} [DecidableEq ι] (s : Finset ι) (X : ι → Matrix (Fin r) (Fin r) ℂ) (a : ι) (ha : a ∉ s)
    (h0 : ∀ i ∈ insert a s, ∀ i' ∈ insert a s, X i * X i' = 0) :
    1 + ∑ i ∈ insert a s, X i = (1 + X a) * (1 + ∑ i ∈ s, X i) := by
  have hz : ∑ i ∈ s, X a * X i = 0 :=
    Finset.sum_eq_zero fun i hi => h0 a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
  rw [Finset.sum_insert ha, add_mul, one_mul, mul_add, mul_one, Finset.mul_sum, hz, add_zero]
  abel
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
