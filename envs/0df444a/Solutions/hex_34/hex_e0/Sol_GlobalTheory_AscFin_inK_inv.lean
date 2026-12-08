-- Prove2me | solution 1 for GlobalTheory.AscFin.inK_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:00:55.993501+00:00
-- url     : https://prove2.me/submissions/0a00eee1-beef-4308-9671-04b8a7f9a695

import Mathlib
import Definitions.hex_6c.hex_73.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TowerEx
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Theorems.hex_42.hex_01.Thm_GlobalTheory_AscFin_mulVec_idAt
import Theorems.hex_97.hex_dd.Thm_GlobalTheory_BesselChar_mt_mul_inv
import Theorems.hex_70.hex_fb.Thm_GlobalTheory_MixModel_mt_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory GlobalTheory.AscFin
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {S : HSp D} {LS : Lat S} {P : GlobalTheory.FinPl.Pl D → Prop}
namespace GlobalTheory.AscFin
theorem _root_.solution {κ : GA D S} (h : InK S LS P κ) : InK S LS P κ⁻¹ :=
  ⟨inv_mem h.1, fun z hz => by rw [h.2 _ (mulVec_idAt _ hz), mulVec_mulVec, mt_mul_inv, one_mulVec]⟩
end GlobalTheory.AscFin
