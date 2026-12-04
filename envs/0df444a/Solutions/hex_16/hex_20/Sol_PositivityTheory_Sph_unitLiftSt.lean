-- Prove2me | solution 1 for PositivityTheory.Sph.unitLiftSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:47:06.14054+00:00
-- url     : https://prove2.me/submissions/a6b7f04a-f1fd-4dcf-a174-bdb57e520158

import Definitions.hex_1d.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_FunDefs
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinPartIdemMulMemIff
import Definitions.hex_b4.hex_64.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnitLiftSt
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ed.hex_2d.Thm_GlobalTheory_EmbChart_tensAt_mul_right
import Theorems.hex_70.hex_63.Thm_PositivityTheory_ThKH_Iwas_at_sgE
import Theorems.hex_32.hex_e9.Thm_PositivityTheory_ThKH_Iwas_comp_sgE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
  PositivityTheory.ThK PositivityTheory.ThKH.Iwas
namespace PositivityTheory.Sph
theorem _root_.solution : UnitLiftSt := by
  intro F E _ _ _ _ _ v y
  have hab : ∀ a b : Ev E v, sgE E v a * sgE E v b = sgE E v (a * b) := fun a b => by
    have e := GlobalTheory.EmbChart.tensAt_mul_right (E := E) v a (sgE E v b)
    rw [comp_sgE] at e
    exact e
  have key : ∀ a b : Ev E v, (1 + sgE E v a) * (1 + sgE E v b) = 1 + sgE E v ((1 + a) * (1 + b) - 1) := fun a b => by
    have e : (1 + a) * (1 + b) - 1 = a + b + a * b := by ring
    rw [e, map_add, map_add, ← hab]
    ring
  refine ⟨⟨1 + sgE E v ((y : Ev E v) - 1), 1 + sgE E v (((y⁻¹ : (Ev E v)ˣ) : Ev E v) - 1), ?_, ?_⟩, ?_, ?_⟩
  · rw [key, show (1 : Ev E v) + ((y : Ev E v) - 1) = y by ring, show (1 : Ev E v) + (((y⁻¹ : (Ev E v)ˣ) : Ev E v) - 1) = _ by ring,
      Units.mul_inv, sub_self, map_zero, add_zero]
  · rw [key, show (1 : Ev E v) + ((y : Ev E v) - 1) = y by ring, show (1 : Ev E v) + (((y⁻¹ : (Ev E v)ˣ) : Ev E v) - 1) = _ by ring,
      Units.inv_mul, sub_self, map_zero, add_zero]
  · change At (evFin F v) (1 + sgE E v _ - 1)
    rw [add_sub_cancel_left]
    exact at_sgE _
  · change compFin F E v (1 + sgE E v _) = _
    rw [map_add, map_one, comp_sgE]
    ring
end PositivityTheory.Sph
