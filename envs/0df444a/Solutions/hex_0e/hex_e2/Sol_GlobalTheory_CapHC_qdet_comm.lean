-- Prove2me | solution 1 for GlobalTheory.CapHC.qdet_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:44:25.067532+00:00
-- url     : https://prove2.me/submissions/d6f9064b-fc16-413f-b8a5-f9e1917032a8

import Mathlib
import Definitions.hex_db.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DiscreteSpectrumResidual_69dbccb7d227a5be
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdeal
import Theorems.hex_a6.hex_d8.Thm_GlobalTheory_CapHC_entry_comm
import Theorems.hex_02.hex_86.Thm_GlobalTheory_CapHC_ite_algebraMap_comm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
noncomputable section
open GlobalTheory GlobalTheory.CapHC
open Formalism.REAL
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CapHC
theorem _root_.solution {r m : ℕ} {X : Fin (r + m) → Fin (r + m) → A} (hX : GlRel X) (v w : ℂ) :
    Commute (qdet (fun p q : Fin m => X (Fin.natAdd r p) (Fin.natAdd r q)) v)
      (qdet (fun p q : Fin r => X (Fin.castAdd m p) (Fin.castAdd m q)) w) := by
  unfold qdet qminor
  refine Commute.sum_left _ _ _ fun α _ => Commute.sum_right _ _ _ fun β _ => ?_
  refine Commute.mul_left (Int.cast_commute _ _) (Commute.mul_right (Int.cast_commute _ _).symm ?_)
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
  unfold Tm
  exact Commute.add_left (ite_algebraMap_comm _ _ _)
    (Commute.add_right (ite_algebraMap_comm _ _ _).symm (entry_comm hX _ _ _ _))
end GlobalTheory.CapHC
