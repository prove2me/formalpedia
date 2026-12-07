-- Prove2me | solution 1 for GlobalTheory.FinDecomp.mk_repm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:13:10.347345+00:00
-- url     : https://prove2.me/submissions/0c3fa731-8152-4352-acd6-28aedb2c1157

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_dd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SubMemOfMkEq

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
theorem _root_.solution {m : ℕ} {Λ : AddSubgroup V} (q : Qm m Λ) :
    (QuotientAddGroup.mk (⟨repm q, repm_mem q⟩ : Λ) : Qm m Λ) = q := by
  have : (⟨repm q, repm_mem q⟩ : Λ) = Quotient.out q := rfl
  rw [this]
  exact QuotientAddGroup.out_eq' q
end GlobalTheory.FinDecomp
