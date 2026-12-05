-- Prove2me | solution 1 for CompanionTheory.D.Upq.DoubleCosetLemmas.Mch.cst
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:18:47.367729+00:00
-- url     : https://prove2.me/submissions/e01a066b-78af-417d-9399-78709838d7c4

import Definitions.hex_f7.hex_b6.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchA
import Definitions.hex_1a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_GaussBinomialTwistedSumIdentityStatement
import Definitions.hex_c2.hex_33.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_DoubleCosetLemmas_MatchB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.DoubleCosetLemmas CompanionTheory.D.Upq.DoubleCosetLemmas.Mch
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp GlobalTheory.WeylGL
open GlobalTheory.LFun.SatCompare GlobalTheory.CompanionTheory.Ipf.Val
open GlobalTheory.SplitHecke (IntM GInt Hk Reps tr yw nKer)
variable {K : Type} [Field K] [NumberField K] {v : HeightOneSpectrum (𝓞 K)}
local notation "𝒪" => HeightOneSpectrum.adicCompletionIntegers K v
theorem solution (q j m : ℕ) : (((((q : ℝ)⁻¹ ^ j) ^ ((m : ℝ) / 2) : ℝ)) : ℂ) =
    ((Real.sqrt q : ℂ) ^ m)⁻¹ ^ j := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h1 : (((q : ℝ)⁻¹ ^ j) ^ ((m : ℝ) / 2) : ℝ) = ((Real.sqrt q ^ m)⁻¹) ^ j := by
    rw [← Real.rpow_natCast ((q : ℝ)⁻¹) j, ← Real.rpow_mul (inv_nonneg.mpr hq), Real.inv_rpow hq,
      inv_pow, ← pow_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]
    congr 2
    push_cast
    ring
  rw [h1]
  push_cast
  rfl
