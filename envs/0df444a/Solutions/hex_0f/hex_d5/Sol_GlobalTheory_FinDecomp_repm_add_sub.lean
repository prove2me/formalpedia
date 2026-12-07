-- Prove2me | solution 1 for GlobalTheory.FinDecomp.repm_add_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:38:29.99458+00:00
-- url     : https://prove2.me/submissions/8e2de343-1ee8-4ca0-85c3-16c7b707d824

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemOfMkEq
import Theorems.hex_11.hex_e4.Thm_GlobalTheory_FinDecomp_mk_repm
import Theorems.hex_91.hex_9c.Thm_GlobalTheory_FinDecomp_sub_mem_of_mk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinDecomp
variable {V : Type} [AddCommGroup V]
namespace GlobalTheory.FinDecomp
theorem _root_.solution {m : ℕ} {Λ : AddSubgroup V} (q q' : Qm m Λ) :
    repm (q + q') - (repm q + repm q') ∈ mLat m Λ := by
  refine sub_mem_of_mk_eq (m := m) (Λ.add_mem (repm_mem q) (repm_mem q')) (repm_mem (q + q')) ?_
  rw [mk_repm]
  conv_rhs => rw [← mk_repm q, ← mk_repm q']
  rfl
end GlobalTheory.FinDecomp
