-- Prove2me | solution 1 for GlobalTheory.MixPer.Check.psiE_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:51:52.144172+00:00
-- url     : https://prove2.me/submissions/267394b0-2ab5-4a0b-bf05-4d5e795217e0

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_7d.hex_87.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SymplecticAdjointInclusionZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_15.hex_19.Thm_GlobalTheory_BesselChar_trace_incA
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.Check
variable {D : D7}
namespace GlobalTheory.MixPer.Check
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (t : AF D.host.F) : psiE ψ (t • half D) = ψ t := by
  rw [psiE, map_smul, half, GlobalTheory.BesselChar.trace_incA]
  have h2 : Module.finrank D.host.F D.host.E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  have : (1 / 2 : D.host.E) = algebraMap D.host.F D.host.E (1 / 2) := by rw [map_div₀, map_one, map_ofNat]
  rw [this, Algebra.trace_algebraMap, h2]
  norm_num
end GlobalTheory.MixPer.Check
