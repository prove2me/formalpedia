-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.RankOneTensors.eq_of_inner_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:16:04.531029+00:00
-- url     : https://prove2.me/submissions/57144cbf-9325-40c8-afdc-2cbbe023035e

import Mathlib
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RankOneTensors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.RankOneTensors
open Formalism.L2.SG.RealObj
variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ v, NormedAddCommGroup (V v)] [∀ v, InnerProductSpace ℂ (V v)]
  {Vt : Type*} [NormedAddCommGroup Vt] [InnerProductSpace ℂ Vt] (T : (∀ v, V v) → Vt)
namespace Formalism.L2.SG.RealObj.RankOneTensors
theorem _root_.solution (hS : Submodule.span ℂ (Set.range T) = ⊤) (a b : Vt)
    (h : ∀ z, ⟪T z, a⟫_ℂ = ⟪T z, b⟫_ℂ) : a = b := by
  rw [← sub_eq_zero]
  have hmem : ∀ w ∈ Submodule.span ℂ (Set.range T), ⟪w, a - b⟫_ℂ = 0 := by
    intro w hw
    refine Submodule.span_induction (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_) (fun c y _ hy => ?_) hw
    · obtain ⟨z, rfl⟩ := hy
      rw [inner_sub_right, h z, sub_self]
    · exact inner_zero_left _
    · rw [inner_add_left, hy, hz, add_zero]
    · rw [inner_smul_left, hy, mul_zero]
  have h2 := hmem (a - b) (by rw [hS]; exact Submodule.mem_top)
  exact inner_self_eq_zero.mp h2
end Formalism.L2.SG.RealObj.RankOneTensors
