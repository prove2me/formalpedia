-- Prove2me | solution 2 for GlobalTheory.Mem.LevPres.generalLinearGroupCastOfEq_mem_twoBlockTri_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T01:42:58.675467+00:00
-- url     : https://prove2.me/submissions/22abb571-eb74-40b3-b5da-241e89ded654

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_5c.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeColPts
import Definitions.hex_a3.hex_25.Def_Formalism_LocalToGlobal_Columns_InputsGenus
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockTriangularBlockIndexOfIffColBlockUTTwoBlockStatement
import Definitions.hex_0f.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopBlockEqOneIffMemColHKStatement
import Definitions.hex_b6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondBlockDetEqBlockDetOfSumPartitionsStatement
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelCharacterTypePrimeEqColumnCharacterStatement
import Definitions.hex_7e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftResidueTwistCharacterEqResCharStatement
import Definitions.hex_e0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePrimesDisjointTwistChosenPrimesStatement
import Definitions.hex_8c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftAdelicFormLevelTypeEqColumnLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LevPres
open Formalism.L2.DIV
theorem solution {κ : Type} [CommRing κ] {m n : ℕ} (h : m = n) (r : ℕ) (g : GL (Fin m) κ) :
    LiftBrg.castGL h g ∈ blockTri (blk2 r) ↔ g ∈ blockTri (blk2 r) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold LiftBrg.castGL; try unfold blockTri; try unfold blk2; first | tauto | simp_all | grind | aesop)
