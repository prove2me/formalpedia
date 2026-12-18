-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.kerEntHyp_true
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T01:27:01.756924+00:00
-- url     : https://prove2.me/submissions/298ad177-5cc0-4d6a-9b31-2ec1ce96cef9

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_c3.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TargetPairingSizesInCoefficientFieldValueGroupStatement
import Definitions.hex_ab.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueChainsKernelDatumSourceSideLatticeStatement
import Definitions.hex_71.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelDatumLatticeTargetSideTrueChainsStatement
import Definitions.hex_29.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntriesFormTrueChainsStatement
import Definitions.hex_d6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntryHypOfTrueColumnChoices
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_34.hex_62.Thm_GlobalTheory_T_kernelDatum_lattice_target_side_trueChains
import Theorems.hex_79.hex_e9.Thm_GlobalTheory_T_kernelEntries_form_true_chains
import Theorems.hex_09.hex_e6.Thm_GlobalTheory_T_targetPairing_sizes_in_coefficientField_valueGroup
import Theorems.hex_da.hex_b5.Thm_GlobalTheory_T_trueChains_kernelDatum_sourceSideLattice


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
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l) (Y : DivX (I.rec7 l Z)) (O : ∀ u a, GL3Theta.LiftObj (I.rec7 l Z) ((I.rec7 l Z).chTw u a)) (Pl : Examples₂.EntPl (I.rec7 l Z)) (Bs : PlaceMatrixFamily (I.rec7 l Z)), I.QpIs Y.Qp → I.StdO l Z Y.Qp O → BasOk Pl O Bs → (∀ u a w, LevFree Y u a w → ∀ i, i ≤ B.R.m → ∀ c τ j k, ∃ x : (I.rec7 l Z).what₂.LL, Bs u a w i c τ j k = Pl.iL w x) → (∀ u a i, i < B.R.m → UnfIsAll (O u a) i) → ColIn.JetsIn I → KerEntHyp Pl O Bs Y (I.tw l l0 Z) := fun I h1 h2 l Z l0 Y O Pl Bs h3 h4 h5 h6 h7 h8 =>
  ⟨GlobalTheory.T.targetPairing_sizes_in_coefficientField_valueGroup I h1 h2 l Z l0 Y O Pl Bs h3 h4 h5 h6 h7 h8, GlobalTheory.T.trueChains_kernelDatum_sourceSideLattice I h1 h2 l Z l0 Y O Pl Bs h3 h4 h5 h6 h7 h8, GlobalTheory.T.kernelDatum_lattice_target_side_trueChains I h1 h2 l Z l0 Y O Pl Bs h3 h4 h5 h6 h7 h8, GlobalTheory.T.kernelEntries_form_true_chains I h1 h2 l Z l0 Y O Pl Bs h3 h4 h5 h6 h7 h8⟩
end GlobalTheory.Mem.Col2.TC
