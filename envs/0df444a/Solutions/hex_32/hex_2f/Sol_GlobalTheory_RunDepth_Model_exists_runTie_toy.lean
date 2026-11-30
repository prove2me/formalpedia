-- Prove2me | solution 1 for GlobalTheory.RunDepth.Model.exists_runTie_toy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:17:58.231355+00:00
-- url     : https://prove2.me/submissions/0c847efe-b478-4e80-9a6f-a6d5ef50ea67

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Theorems.hex_90.hex_96.Thm_GlobalTheory_RunDepth_Model_exists_runTie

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
theorem _root_.solution (T : Core D) (EX : ErrX D) (Tp : ParamsT D L Pm) (hK : DV.KapDef D)
    (v0 : InfinitePlace D.what₂.LL) (Tw0 : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))) (j : ℕ) (hj : InR D j) :
    letI := Formalism.MainNotions.ModuliIntegralCharts.H1.GaugeR.barStar T.Q.H
    letI := (intMap T).toAlgebra
    haveI := intMap_integral T
    letI := (hostMap D).toAlgebra
    ∃ O : OnObj (exampleIndefiniteData D.what₂.LL v0 Tw0 0) Unit exampleC, RunTie T EX Tp hK O fun _ => j :=
  ⟨_, exists_runTie T EX Tp hK (exampleObject D.what₂.LL v0 Tw0) (fun _ => j) fun _ => hj⟩
end GlobalTheory.RunDepth.Model
