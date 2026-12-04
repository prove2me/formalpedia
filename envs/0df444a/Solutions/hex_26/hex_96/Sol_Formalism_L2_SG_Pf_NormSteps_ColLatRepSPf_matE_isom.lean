-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf.matE_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:47:04.728636+00:00
-- url     : https://prove2.me/submissions/525469b8-4cdd-4a48-a3ee-158cef2665d5

import Mathlib
import Definitions.hex_ae.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsB
import Definitions.hex_63.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormStepsColLatRepS
import Theorems.hex_c5.hex_59.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_matE_repr
import Theorems.hex_4e.hex_78.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_hT_expand
import Theorems.hex_11.hex_23.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_qform
import Theorems.hex_b4.hex_36.Thm_Formalism_L2_SG_Pf_NormSteps_ColLatRepSPf_mapM_unitary
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NormSteps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
theorem _root_.solution (M : GL (Fin X.B.I.n) X.B.I.E) (hM : M ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J) :
    matE X M ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT := by
  have key : ∀ a b : (VS D).V,
      (VS D).hT a b = star (X.bas.equivFun a) ⬝ᵥ (mapM X X.B.I.J *ᵥ X.bas.equivFun b) := by
    intro a b
    rw [hT_expand X, ← qform X]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [X.J_eq]
  show ∀ x y, (VS D).hT (matE X M x) (matE X M y) = (VS D).hT x y
  intro x y
  rw [key, key, matE_repr, matE_repr, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mapM_unitary X M hM]
end Formalism.L2.SG.Pf.NormSteps.ColLatRepSPf
