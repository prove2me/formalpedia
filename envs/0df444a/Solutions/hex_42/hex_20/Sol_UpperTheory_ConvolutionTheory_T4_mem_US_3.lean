-- Prove2me | solution 3 for UpperTheory.ConvolutionTheory.T4.mem_US
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:03:10.981286+00:00
-- url     : https://prove2.me/submissions/e50b2f57-9e9b-422c-9657-dd30ed8190da

import Definitions.hex_83.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_QuotStage
import Definitions.hex_c7.hex_9c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SplitEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology Filter UpperTheory.ConvolutionTheory.G
open scoped ENNReal Pointwise
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.T4
variable {V G Gi : Type} {Gv : V → Type} [Group G] [Group Gi] [∀ v, Group (Gv v)]
theorem solution {p : ∀ v, G →* Gv v} {K : ∀ v, Subgroup (Gv v)} {S : Finset V} {g : G} :
    g ∈ US p K S ↔ ∀ v ∉ S, p v g ∈ K v := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
