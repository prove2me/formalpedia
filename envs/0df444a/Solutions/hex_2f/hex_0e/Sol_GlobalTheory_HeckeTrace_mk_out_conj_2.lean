-- Prove2me | solution 2 for GlobalTheory.HeckeTrace.mk_out_conj
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:25:09.156085+00:00
-- url     : https://prove2.me/submissions/c41212a0-30a3-4274-9441-6a66aa615cd8

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_b6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateEigenSubDegreeEq
import Definitions.hex_0e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldedEqOrbitalReps
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevelStatement
import Definitions.hex_96.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromPStatement
import Definitions.hex_4e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTestProductSupportFiniteLeftCosetsStatement
import Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairAdelicProdUnramifiedEmbeddingInjec
import Definitions.hex_39.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceDefiniteFormEqSumConjClasses
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.HeckeTrace
variable {Γ H V : Type} [Group Γ] [Group H] [AddCommGroup V] [Module ℂ V]
theorem _root_.solution (c : ConjClasses Γ) : ConjClasses.mk (Quotient.out c) = c := by
  first | exact Quotient.out_eq c | exact Quotient.out_eq' c | simp [ConjClasses.mk]
