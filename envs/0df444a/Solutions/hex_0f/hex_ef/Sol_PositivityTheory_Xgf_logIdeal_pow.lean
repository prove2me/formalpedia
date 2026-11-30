-- Prove2me | solution 1 for PositivityTheory.Xgf.logIdeal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:24:27.010095+00:00
-- url     : https://prove2.me/submissions/a90a8335-0fbd-4dfa-9de1-d37776d7851c

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LogIdealMulSpanMapStatement
import Definitions.hex_2d.hex_a4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_NIdealSum
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9f.hex_f7.Thm_GlobalTheory_T_log_ideal_mul_span_map
import Theorems.hex_41.hex_7a.Thm_PositivityTheory_Xgf_log_ideal_mul_span_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open PositivityTheory PositivityTheory.Xgf
namespace PositivityTheory.Xgf
theorem _root_.solution (E : Type) [Field E] [NumberField E] (p : Nat.Primes) (j : 𝓞 E →+* ℂ_[p])
    (hj : Function.Injective j) (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) :
    ∀ n : ℕ, logIdeal j (I ^ n) = n * logIdeal j I := by
  intro n
  induction n with
  | zero =>
    have h1 := (GlobalTheory.T.log_ideal_mul_span_map E p j hj).2.1 1
    rw [Ideal.span_singleton_one, map_one, norm_one, Real.log_one] at h1
    simpa using h1
  | succ n ih =>
    rw [pow_succ, (GlobalTheory.T.log_ideal_mul_span_map E p j hj).1 _ _ (pow_ne_zero _ hI) hI, ih]
    push_cast
    ring
end PositivityTheory.Xgf
