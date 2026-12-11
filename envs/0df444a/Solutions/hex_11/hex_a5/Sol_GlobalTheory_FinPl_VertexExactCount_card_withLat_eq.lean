-- Prove2me | solution 1 for GlobalTheory.FinPl.VertexExactCount.card_withLat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-11T05:01:39.323601+00:00
-- url     : https://prove2.me/submissions/5d967635-1eff-44bd-abdc-8632ce9704a1

import Mathlib
import Definitions.hex_76.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleUnif
import Definitions.hex_ab.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleUnfoldingStepAtGluedFinitePlace
import Definitions.hex_28.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedPlaceSourceConstantProofStatement
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedPlaceDoubleStepExactSignedConstant
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_FinPl_VertexExactCount_card_withLat_smul
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_24.hex_a7.Thm_GlobalTheory_Idele_exists_smul_eq
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer lastPair cosetInd InDual mainDatum)
open GlobalTheory.FinPl.Comm (fpair)
open GlobalTheory.FinPl.Vertex
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.VertexExactCount
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.FinPl.VertexExactCount
theorem _root_.solution (Q Q₀ : Pair k n) : (withLat Q.lat).card = (withLat Q₀.lat).card := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GL n k) Q₀ Q
  rw [← hg, Pair.smul_lat, card_withLat_smul]
end GlobalTheory.FinPl.VertexExactCount
