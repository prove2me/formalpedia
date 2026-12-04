-- Prove2me | solution 1 for GlobalTheory.AdjDatumMove.red_actO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:14.228622+00:00
-- url     : https://prove2.me/submissions/435b7f61-bfcc-450b-817e-7d3b40037886

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Theorems.hex_93.hex_b9.Thm_GlobalTheory_AdjDatumMove_red_mul
import Theorems.hex_e7.hex_76.Thm_GlobalTheory_AdjDatumMove_frMapAdj_actO
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdjDatumMove
variable {D : D7}
namespace GlobalTheory.AdjDatumMove
theorem _root_.solution (S T : HSp D) (βS : GL (Fin S.rank) (Lev.EAf D)) (βT : GL (Fin T.rank) (Lev.EAf D))
    {g : GA D S} {h : GA D T} (hg : finE S g ∈ St βS) (hh : finE T h ∈ St βT) {x : WO S T}
    (hx : IsIntM (frMapAdj S T βS βT x)) :
    IsIntM (frMapAdj S T βS βT (actO S T g h x)) ∧ ∀ PP : Pl D.host.E,
      redM PP (frMapAdj S T βS βT (actO S T g h x)) =
        (redFn βS PP (finE S g)).val * redM PP (frMapAdj S T βS βT x) * ((redFn βT PP (finE T h))⁻¹).val := by
  obtain ⟨yy, hyy⟩ := hg
  obtain ⟨zz, hzz⟩ := hh
  have hA := frMapAdj_actO S T βS βT hyy hzz x
  obtain ⟨hint, hred⟩ := red_mul (Formalism.L2.Herm.intAf D.host.F D.host.E) yy.val (zz⁻¹).val hx hA
  refine ⟨hint, fun PP => ?_⟩
  rw [← hyy, ← hzz, redFn_frGL, redFn_frGL, ← map_inv (Formalism.UG.bc (Formalism.L2.DIV.resS D.host.F PP)) zz]
  exact hred (Formalism.L2.DIV.resS D.host.F PP)
end GlobalTheory.AdjDatumMove
