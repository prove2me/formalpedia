-- Prove2me | solution 1 for GlobalTheory.DblBoxHaar.top_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:54:28.74688+00:00
-- url     : https://prove2.me/submissions/a115cfa9-d058-4a9f-8e86-9f4dcf01507a

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActOOneOne
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceBoxProductInnerFactorizes
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
open Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasMat GlobalTheory.SplitWeil.matrixMeasurableSpace
noncomputable section
open GlobalTheory GlobalTheory.DblBoxHaar
open MeasureTheory GlobalTheory.DblBox
variable {D : D7} {S T : HSp D}
namespace GlobalTheory.DblBoxHaar
theorem _root_.solution {g : WO S (GlobalTheory.Doubling.dblSp T)} (hg : g ∈ ratL (GlobalTheory.Doubling.dblSp T) S) : top g ∈ ratL T S := by
  obtain ⟨γ, rfl⟩ := hg
  exact ⟨γ.submatrix (finSumFinEquiv ∘ Sum.inl) id, by ext i j; rfl⟩
end GlobalTheory.DblBoxHaar
