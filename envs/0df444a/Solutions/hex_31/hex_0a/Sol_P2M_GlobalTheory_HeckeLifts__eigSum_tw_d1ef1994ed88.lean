-- Prove2me | solution 1 for P2M_GlobalTheory_HeckeLifts__eigSum_tw_d1ef1994ed88
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:10.532069+00:00
-- url     : https://prove2.me/submissions/f1511b96-663f-4280-a135-20ed47e46e35

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Definitions.hex_1e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeThetaLiftTwistedModelIffUntwisted
import Theorems.hex_04.hex_f5.Thm_P2M_GlobalTheory_HeckeLifts__eigAt_tw_10cb5d9004c0
import Theorems.hex_19.hex_2e.Thm_P2M_GlobalTheory_HeckeLifts__sub_iSup_c4edf6f6d11f
import Theorems.hex_46.hex_98.Thm_P2M_GlobalTheory_HeckeLifts__sub_iSup_prop_eceab6240b9b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
section Twist
end Twist
end Formalism.IndefR.Links
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open Formalism.L2.Col
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.HeckeLifts₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {s : Bool} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution {I : Type} (h : I → Module.End ℂ E) (Q : (I → ℂ) → Prop) :
    eigSum (fun i => (Tw.map s (h i) : Module.End ℂ (Tw s E))) Q = Tw.sub s (eigSum h fun x => Q fun i => cj s (x i)) := by
  unfold eigSum
  rw [sub_iSup]
  simp only [sub_iSup_prop, eigAt_tw]
  have hcc : ∀ y : I → ℂ, (fun i => cj s (cj s (y i))) = y := fun y => funext fun i => cj_cj s (y i)
  refine le_antisymm (iSup₂_le fun y hy => le_iSup₂_of_le (fun i => cj s (y i)) (by rw [hcc]; exact hy) le_rfl)
    (iSup₂_le fun x hx => le_iSup₂_of_le (fun i => cj s (x i)) hx ?_)
  rw [hcc]
