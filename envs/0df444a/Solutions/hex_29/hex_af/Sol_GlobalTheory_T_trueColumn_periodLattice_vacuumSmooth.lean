-- Prove2me | solution 1 for GlobalTheory.T.trueColumn_periodLattice_vacuumSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:22:44.114965+00:00
-- url     : https://prove2.me/submissions/d2b29674-07be-4dd7-b0d8-c742c4e5f3e4

import Mathlib
import Definitions.hex_76.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnPeriodLatticeVacuumSmooth
import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_0d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueColumnPeriodLatticeVacuumSmoothStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_b9.hex_e4.Thm_GlobalTheory_Mem_Col2_TC_laHyp_eSmooth_true


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (a : I.ι) (u : B.Word) (i : ℕ), i < B.R.m → I.A.LaHyp (B.R.N i) (B.R.N (i + 1)) (ColIn.Sb I a u) ∧ I.A.ESmooth (B.R.N i) (B.R.N (i + 1)) := by
  first | exact @GlobalTheory.Mem.Col2.TC.laHyp_eSmooth_true | exact GlobalTheory.Mem.Col2.TC.laHyp_eSmooth_true | (intros; apply GlobalTheory.Mem.Col2.TC.laHyp_eSmooth_true <;> assumption)
end _root_.GlobalTheory.T
