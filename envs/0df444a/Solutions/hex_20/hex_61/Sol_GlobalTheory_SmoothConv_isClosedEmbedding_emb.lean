-- Prove2me | solution 1 for GlobalTheory.SmoothConv.isClosedEmbedding_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:16:59.303192+00:00
-- url     : https://prove2.me/submissions/082652bd-1ada-4cf5-98b7-2ea6c30ae1f6

import Mathlib
import Definitions.hex_5b.hex_55.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_HermitianFormUnitaryOneOne
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
import Definitions.hex_17.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothContinuousConvolutionRealPointsUnitary
import Theorems.hex_ca.hex_71.Thm_Formalism_REAL_uJEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff Topology
noncomputable section
open GlobalTheory GlobalTheory.SmoothConv
variable (I : AutInst)
namespace GlobalTheory.SmoothConv
theorem _root_.solution : Topology.IsClosedEmbedding (emb I) :=
  Topology.IsClosedEmbedding.piMap (f := fun v (g : UJ (I.ε v)) => (fun i j => uMat g i j : Fin I.n → Fin I.n → ℂ))
    fun v => (uJEmb I.n (I.ε v)).1
end GlobalTheory.SmoothConv
