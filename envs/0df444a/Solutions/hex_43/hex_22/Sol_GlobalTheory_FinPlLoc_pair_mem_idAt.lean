-- Prove2me | solution 1 for GlobalTheory.FinPlLoc.pair_mem_idAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:01:32.149608+00:00
-- url     : https://prove2.me/submissions/eaf6b647-b396-4247-ba01-e69351093670

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.FinPlLoc
variable {D : D7}
namespace GlobalTheory.FinPlLoc
theorem _root_.solution (P : Pl D → Prop) (α : Af D.host.F) (hα : ∀ v, ¬ P v → evalV D.host.F v α = 0)
    (e : D.host.E) : pairA D.host.F 0 α ⊗ₜ[D.host.F] e ∈ idAt D P := by
  unfold idAt
  refine Ideal.mem_inf.2 ⟨RingHom.mem_ker.2 (infPart_pair _ _), ?_⟩
  refine Submodule.mem_iInf _ |>.2 fun w => RingHom.mem_ker.2 ?_
  rw [compAt_pair, hα w.1 w.2]
  exact TensorProduct.zero_tmul _ _
end GlobalTheory.FinPlLoc
