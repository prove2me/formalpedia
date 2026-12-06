-- Prove2me | solution 1 for GlobalTheory.LKDef.DMove.dell_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:00:21.069215+00:00
-- url     : https://prove2.me/submissions/9d10de97-2d81-48b5-97b6-42cc51a0475d

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_b9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoveMarkOfIrreducible
import Definitions.hex_ef.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEigenbasisPsiInfinitePlaceDistinctRoots
import Definitions.hex_f0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTotallyRealEvenNegPlacesLocalNormStatement
import Definitions.hex_00.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmFieldConjExtendsOfAdjoinAbsSqStatement
import Definitions.hex_1d.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicUnitCarryingFormToNormMultipleStatement
import Definitions.hex_94.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivialOverRealsOfGramCongruentStatement
import Definitions.hex_2c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalCongrOfSimilitudeDistinctEigenvaluStatement
import Definitions.hex_e6.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalSignOfPositiveEigenvectorOnePositiveStatement
import Definitions.hex_03.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEqStatement
import Definitions.hex_34.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefOfHermitianMatrixPositiveIndexEqZeroStatement
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedSimilitudePairMinpolyRootsNormSqEqStatement
import Definitions.hex_6b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardSubtypeEqOfMultiset
import Definitions.hex_21.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolynomialMoveDefiniteSimilitudePairMarked
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_LKDef_DMove_norm_eig_of_def
import Theorems.hex_69.hex_04.Thm_GlobalTheory_LKDef_DMove_deigenbasis
import Theorems.hex_80.hex_4d.Thm_GlobalTheory_LKDef_DMove_dform_laws
import Theorems.hex_d6.hex_3d.Thm_GlobalTheory_LKDef_DMove_dform_ne
import Theorems.hex_b6.hex_c6.Thm_GlobalTheory_LKDef_DMove_eig_vec
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDef GlobalTheory.LKDef.DMove
open GlobalTheory.LKMid.MoveMark
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
namespace GlobalTheory.LKDef.DMove
theorem _root_.solution (Q : DPair G) (w : InfinitePlace G.F) (z : ℂ) (hz : Q.pol.eval₂ w.embedding z = 0) :
    ‖z‖ ^ 2 = ((Q.c : ℚ) : ℝ) := by
  obtain ⟨Z, lam, _, hroot, hZ⟩ := deigenbasis Q w
  obtain ⟨i, rfl⟩ := (hroot z).1 hz
  obtain ⟨h1, h2, h3⟩ := dform_laws Q w
  obtain ⟨hx0, hx⟩ := eig_vec _ Z lam hZ i
  exact norm_eig_of_def _ _ _ (dform_ne Q w) (by rw [h3]; norm_cast) _ _ hx0 hx
end GlobalTheory.LKDef.DMove
