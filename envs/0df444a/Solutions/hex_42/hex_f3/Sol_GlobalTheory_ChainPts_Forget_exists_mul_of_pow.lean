-- Prove2me | solution 1 for GlobalTheory.ChainPts.Forget.exists_mul_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:09:27.545766+00:00
-- url     : https://prove2.me/submissions/b5fbc4f7-ab1f-47c5-b218-1cf6d49edf8f

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_af.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainPtsWStOfEqChainSt
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.QCoh GlobalTheory.Vert GlobalTheory.MixedLocalChains GlobalTheory.ChainPts
open GlobalTheory GlobalTheory.ChainPts GlobalTheory.ChainPts.Forget
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {a b w : R} {n : ℕ}
    (hn : n ≠ 0) (h : b ^ n = w * a ^ n) : ∃ t, b = a * t := by
  by_cases ha : a = 0
  · subst ha
    rw [zero_pow hn, mul_zero] at h
    exact ⟨0, by simp [eq_zero_of_pow_eq_zero h]⟩
  · let K := FractionRing R
    have haK : algebraMap R K a ≠ 0 :=
      fun h0 => ha (IsFractionRing.injective R K (by simpa using h0))
    let x : K := algebraMap R K b / algebraMap R K a
    have hxn : x ^ n = algebraMap R K w := by
      dsimp [x]
      rw [div_pow, ← map_pow, h, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero n haK)]
    have hint : IsIntegral R x := by
      refine ⟨Polynomial.X ^ n - Polynomial.C w, Polynomial.monic_X_pow_sub_C w hn, ?_⟩
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, hxn]
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    refine ⟨t, IsFractionRing.injective R K ?_⟩
    rw [map_mul, ht]
    dsimp [x]
    rw [mul_div_cancel₀ _ haK]
