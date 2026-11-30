-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.continuous_ps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:04:20.755156+00:00
-- url     : https://prove2.me/submissions/c1c07612-ede7-4abf-be07-fb6ce8030e51

import Mathlib
import Definitions.hex_8f.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_CellVecFixed
import Definitions.hex_48.hex_16.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenCpt
import Definitions.hex_e6.hex_94.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenLin
import Definitions.hex_c0.hex_f0.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenFun
import Theorems.hex_06.hex_ff.Thm_DiscreteGroups_sglob_DzType_blk_eOne
import Theorems.hex_92.hex_70.Thm_DiscreteGroups_sglob_DzType_eOne_mk
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] DiscreteGroups.sglob.DzType.blk_eOne
attribute [local simp] DiscreteGroups.sglob.DzType.eOne_mk



set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (f : PS k m) : Continuous f.1.1 := by
  rw [continuous_iff_continuousAt]
  intro g₀
  have hU : IsOpen {x : GL (Fin m) k | ind (parab k (eOne m))
      ((twist (ofChar (1 : Levi k (fun _ : Fin m => Fin 1) →* ℂˣ)) (deltaHalf k _)).comp (leviProj k (eOne m))) x f.1 =
        f.1} := f.2
  have h1 : (1 : GL (Fin m) k) ∈ {x : GL (Fin m) k | ind (parab k (eOne m))
      ((twist (ofChar (1 : Levi k (fun _ : Fin m => Fin 1) →* ℂˣ)) (deltaHalf k _)).comp (leviProj k (eOne m))) x f.1 =
        f.1} := by simp
  have hc : Continuous fun x : GL (Fin m) k => g₀⁻¹ * x := continuous_const.mul continuous_id
  have hmem := hc.continuousAt.preimage_mem_nhds (x := g₀) (by rw [inv_mul_cancel]; exact hU.mem_nhds h1)
  have hev : (fun _ => f.1.1 g₀) =ᶠ[nhds g₀] f.1.1 := by
    refine Filter.mem_of_superset hmem fun x hx => ?_
    have h2 : f.1.1 (g₀ * (g₀⁻¹ * x)) = f.1.1 g₀ := congrArg (fun F => F.1 g₀) hx
    rw [mul_inv_cancel_left] at h2
    exact h2.symm
  exact continuousAt_const.congr hev
end DiscreteGroups.sglob.DzType
