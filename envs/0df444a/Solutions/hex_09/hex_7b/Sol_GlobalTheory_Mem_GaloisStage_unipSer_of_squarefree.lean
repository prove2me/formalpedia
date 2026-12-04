-- Prove2me | solution 1 for GlobalTheory.Mem.GaloisStage.unipSer_of_squarefree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:17:58.542651+00:00
-- url     : https://prove2.me/submissions/dd8e9609-6dba-4b1a-804c-12ed98cb2ed4

import Mathlib
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEq
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_DedekindZetaEqSumRealEisenstein
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_42.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingHomOfIsIntegral
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GaloisStage
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open scoped Pointwise
variable {R : Ranks}
variable {H : Host R} {what₂ : Rows.Data R}
namespace GlobalTheory.Mem.GaloisStage
theorem _root_.solution {K : Type} [Field K] {r : ℕ} (hr : 2 ≤ r) (A : Type) [Ring A] {f : K[X]}
    (hf : Squarefree f) : unipSer K r A f = 0 := by
  refine if_neg fun h => ?_
  have h1 : IsUnit (X - 1 : K[X]) := hf _ (by rw [h, ← sq]; exact pow_dvd_pow _ hr)
  have h2 := natDegree_eq_zero_of_isUnit h1
  have h3 := (monic_unip (K := K) 1).2
  rw [pow_one] at h3
  omega
end GlobalTheory.Mem.GaloisStage
