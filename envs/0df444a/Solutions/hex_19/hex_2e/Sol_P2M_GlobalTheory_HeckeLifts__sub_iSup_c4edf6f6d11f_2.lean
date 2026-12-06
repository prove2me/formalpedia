-- Prove2me | solution 2 for P2M_GlobalTheory_HeckeLifts__sub_iSup_c4edf6f6d11f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:38:15.754064+00:00
-- url     : https://prove2.me/submissions/5958e775-3828-4c88-80be-26edc179c5f2

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Definitions.hex_1e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeThetaLiftTwistedModelIffUntwisted
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub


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
namespace GlobalTheory.HeckeLifts₂
theorem _root_.solution {ι : Type} (V : ι → Submodule ℂ E) : Tw.sub s (⨆ c, V c) = ⨆ c, Tw.sub s (V c) := by
  refine le_antisymm (fun x hx => ?_) (iSup_le fun c v hv => (le_iSup V c) hv)
  exact Submodule.iSup_induction V (motive := fun y => (Tw.mk s y : Tw s E) ∈ ⨆ c, Tw.sub s (V c)) hx
    (fun c y hy => Submodule.mem_iSup_of_mem c hy) (zero_mem _) (fun a b ha hb => add_mem ha hb)
end GlobalTheory.HeckeLifts₂
