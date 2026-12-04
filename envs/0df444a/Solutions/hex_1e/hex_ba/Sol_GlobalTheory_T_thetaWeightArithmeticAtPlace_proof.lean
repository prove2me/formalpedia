-- Prove2me | solution 1 for GlobalTheory.T.thetaWeightArithmeticAtPlace_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:29:00.149512+00:00
-- url     : https://prove2.me/submissions/6b8abf17-411e-440e-891e-256383936cc1

import Mathlib
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_c7.hex_7a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_InfinityTypes
import Definitions.hex_11.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProofStatement
import Theorems.hex_ff.hex_bc.Thm_GlobalTheory_PairWeightArith_arithAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (i : Fin D.R.m) (τ : D.what₂.Tau), GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes.ArithAt D i τ := by
  first | exact @GlobalTheory.PairWeightArith.arithAt | exact GlobalTheory.PairWeightArith.arithAt | (intros; apply GlobalTheory.PairWeightArith.arithAt <;> assumption)
end _root_.GlobalTheory.T
