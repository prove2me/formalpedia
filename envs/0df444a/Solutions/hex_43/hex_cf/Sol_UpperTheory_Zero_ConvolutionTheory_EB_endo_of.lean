-- Prove2me | solution 1 for UpperTheory.Zero.ConvolutionTheory.EB.endo_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:31:39.258189+00:00
-- url     : https://prove2.me/submissions/85edc9d7-3099-4e04-a598-3c2aa67f6ea2

import Definitions.hex_67.hex_1a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_SphComm2
import Definitions.hex_ec.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GaloisFromTraceFormula_EvaluationAtUnitaryOne
import Definitions.hex_38.hex_86.Def_Development_AutomorphicArithmetic_Foundations_Convolution_EndomorphismSlices_CuspReadPTrue
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.Desc
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf TypeB TypeH)
open UpperTheory.V.Z.Tf.GlobalTraceComparison
open UpperTheory.V.Af.Bc (cPl)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open UpperTheory UpperTheory.Zero UpperTheory.Zero.ConvolutionTheory UpperTheory.Zero.ConvolutionTheory.EB
attribute [local instance] borelG borelF borelA borelH
namespace UpperTheory.Zero.ConvolutionTheory.EB
theorem _root_.solution (P : Pred) (h : EndoP P) : EndoBlock := by
  intro E _ _ _ hE a b hab S hS l₁ l₂ Z hZ φ h1 h2
  obtain ⟨J, hJ, D₁, D₂, B₁, B₂, a1, -, a3⟩ := h E hE a b hab S hS l₁ l₂ Z hZ φ h1 h2
  exact ⟨J, hJ, D₁, D₂, B₁, B₂, a1, fun T hT hd e₁ e₂ ρ hρ hv =>
    a3 T (fun w hw => (hT w hw).1) hd e₁ e₂ ρ (fun w hw hn => absurd (hT w hw).2 hn) hρ hv⟩
end UpperTheory.Zero.ConvolutionTheory.EB
