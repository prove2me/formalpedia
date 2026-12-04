-- Prove2me | solution 1 for GlobalTheory.FunObj.neg_sub_mem_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:53:01.757023+00:00
-- url     : https://prove2.me/submissions/41cb0759-a21e-4189-bf8e-d3af775adcf1

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_49.hex_fd.Thm_GlobalTheory_SignedHC_neg_mem_block
import Theorems.hex_c8.hex_51.Thm_GlobalTheory_SignedHC_sub_mem_block


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
namespace GlobalTheory.FunObj
theorem _root_.solution {c h x : ℚ} {t : ℕ} : -x - h ∈ TPar.block (-c - h) t ↔ x ∈ TPar.block c t := by
  rw [sub_eq_add_neg (-c) h, ← sub_mem_block, sub_neg_eq_add, sub_add_cancel]
  exact neg_mem_block
end GlobalTheory.FunObj
