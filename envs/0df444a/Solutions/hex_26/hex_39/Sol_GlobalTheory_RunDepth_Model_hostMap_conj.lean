-- Prove2me | solution 1 for GlobalTheory.RunDepth.Model.hostMap_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:55:08.227023+00:00
-- url     : https://prove2.me/submissions/f4ce0de6-4d9e-40f5-8d21-5d9a97616d4e

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
namespace GlobalTheory.RunDepth.Model
theorem _root_.solution (T : Core D) (a : 𝓞 D.host.E) : star (hostMap D a) = hostMap D (T.Q.H.bar a) := by
  apply D.what₂.embLL.injective
  rw [D.starLL_cx]
  have e : ∀ b : 𝓞 D.host.E, D.what₂.embLL (hostMap D b) = D.host.φ₀ (b : D.host.E) := fun b =>
    DFunLike.congr_fun D.embE_φ₀ (b : D.host.E)
  rw [e, e, T.Q.H.bar_eq, IsCMField.complexEmbedding_complexConj]
end GlobalTheory.RunDepth.Model
