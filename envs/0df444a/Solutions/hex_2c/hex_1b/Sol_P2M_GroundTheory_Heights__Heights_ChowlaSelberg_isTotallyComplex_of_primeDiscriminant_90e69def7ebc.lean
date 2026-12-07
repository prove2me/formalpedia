-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_isTotallyComplex_of_primeDiscriminant_90e69def7ebc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:46.143985+00:00
-- url     : https://prove2.me/submissions/59115fb1-75cf-4950-8f84-ec36eaaa08a0

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWUnitOffPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField NumberField.InfinitePlace Module GroundTheory.Global GroundTheory.Global.Elliptic FractionalIdeal
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution [Algebra.IsQuadraticExtension ℚ K]
    (S : PrimeDiscriminant K) : IsTotallyComplex K := by
  rw [← nrRealPlaces_eq_zero_iff]
  have h2 : finrank ℚ K = 2 := Algebra.IsQuadraticExtension.finrank_eq_two ℚ K
  have hr := card_add_two_mul_card_eq_rank (K := K)
  have hs := sign_discr (K := K)
  rw [S.discr_eq] at hs
  have hd : (0 : ℤ) < S.d := by exact_mod_cast S.prime.pos
  rw [Int.sign_eq_neg_one_of_neg (by omega)] at hs
  rcases Nat.even_or_odd (nrComplexPlaces K) with he | ho
  · rw [he.neg_one_pow] at hs
    norm_num at hs
  · obtain ⟨m, hm⟩ := ho
    omega
end GroundTheory.Heights₂.Heights.ChowlaSelberg
