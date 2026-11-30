-- Prove2me | solution 1 for MassDataIdxSteps.imA_inMod_glob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:45:33.125207+00:00
-- url     : https://prove2.me/submissions/5b7a1fbc-9d5b-4325-a6a8-702be4d273c8

import Definitions.hex_32.hex_6b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAScPOneInt
import Definitions.hex_9e.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImASubKpp
import Theorems.hex_30.hex_d7.Thm_MassDataIdxSteps_imA_lift_mL
import Theorems.hex_21.hex_18.Thm_MassDataIdxSteps_imA_lift_sp
import Theorems.hex_d3.hex_29.Thm_MassDataIdxSteps_imA_vecV_sub
import Theorems.hex_79.hex_14.Thm_MassDataIdxSteps_imA_vec_ext
import Theorems.hex_cc.hex_1c.Thm_P2M_MassDataIdxSteps_imA_vecV_add__7ec6b575e4bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge MassDataIdxStIm PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
namespace MassDataIdxSteps
theorem _root_.solution (p : TypX X) (m : ℕ) (S : Set (Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F))
    (w : Fin X.B.I.n → X.B.I.E ⊗[X.B.I.F] Formalism.MainNotions.S.Af X.B.I.F)
    (hs : ∀ v, v ≠ p.1 → PI.FinKW.vecV X.B.I v w = 0)
    (h : InModP X p m (PI.FinKW.vecV X.B.I p.1 '' S) (PI.FinKW.vecV X.B.I p.1 w)) :
    InMod X.B.I m S w := by
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.mp h
  obtain ⟨A, hA, h1, h2⟩ := imA_lift_sp X p S ha
  obtain ⟨B, hB, h3, h4⟩ := imA_lift_mL X p m hb'
  have hw : w = A + B := by
    rw [← sub_eq_zero]
    apply imA_vec_ext X
    intro v
    rw [imA_vecV_sub, imA_vecV_add']
    by_cases hv : v = p.1
    · subst hv; rw [h1, h3, hab, sub_self]
    · rw [hs v hv, h2 v hv, h4 v hv, add_zero, sub_zero]
  rw [hw]
  exact Submodule.mem_sup.mpr ⟨A, hA, B, hB, rfl⟩
end MassDataIdxSteps
