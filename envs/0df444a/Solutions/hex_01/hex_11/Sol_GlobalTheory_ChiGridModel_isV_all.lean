-- Prove2me | solution 1 for GlobalTheory.ChiGridModel.isV_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:59.607283+00:00
-- url     : https://prove2.me/submissions/228f8dc8-8a23-4534-bdfa-d56cb2fe7298

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_b3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpaceOfSignature
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSpaceAddSignatureExists
import Definitions.hex_a8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiDiagonalEpsilonGramMulVec
import Definitions.hex_3b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StaircaseIdealConjugateInverse
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
import Definitions.hex_27.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeOfMemChiGridBadPlaces
import Definitions.hex_ba.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridFirstColumnSpaceRankSignatureSelfDual
import Definitions.hex_b8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOverBoth
import Definitions.hex_d6.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfOrderDvd
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_45.hex_95.Thm_GlobalTheory_ChiGrid_colY_isV
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChiGridModel
variable {D : D7}
namespace GlobalTheory.ChiGridModel
theorem _root_.solution {T : Type} {L : LevCh D T} {μ0 : T} (hL : L.Is μ0) {sc : Consts} (G : GridData L sc) {X : Node}
    (h : X.InRange D.R.m) : (G.node X).IsV (X.rank D) (X.neg D.R.m) := by
  by_cases h0 : ∀ j, X ≠ .grid 0 j
  · exact G.isV h h0
  · push Not at h0
    obtain ⟨j, rfl⟩ := h0
    exact GlobalTheory.ChiGrid.colY_isV D T L μ0 hL j h.2
end GlobalTheory.ChiGridModel
