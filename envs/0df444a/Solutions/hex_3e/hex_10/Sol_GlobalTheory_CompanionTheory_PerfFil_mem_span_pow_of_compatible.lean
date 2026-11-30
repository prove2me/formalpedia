-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfFil.mem_span_pow_of_compatible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:53.694117+00:00
-- url     : https://prove2.me/submissions/d15272d2-c565-4dd5-9c09-d184cfdd4569

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_0b.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationSpanDividedPowers
import Definitions.hex_de.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PrimePowAnnihilatorReductionStatement
import Definitions.hex_34.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrimeStatement
import Definitions.hex_f4.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftSurjectiveKernelLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfFil
namespace GlobalTheory.CompanionTheory.PerfFil
theorem _root_.solution {T : Type*} [CommRing T] (p : ℕ) {B : ℕ → Type*} [∀ n, CommRing (B n)]
    (f : ∀ n, T →+* B n) (red : ∀ n, B (n + 1) →+* B n) (r : ∀ n, B (n + 1) →+* B 1)
    (hred : ∀ n z, red n (f (n + 1) z) = f n z) (hr : ∀ n z, r n (f (n + 1) z) = f 1 z)
    (hmul : ∀ n x, (p : B (n + 1)) ^ n * x = 0 → r n x = 0)
    (hone : ∀ z, f 1 z = 0 → z ∈ Ideal.span {(p : T)}) (n : ℕ) (z : T) (hz : f n z = 0) :
    z ∈ Ideal.span {(p : T) ^ n} := by
  induction n generalizing z with
  | zero => rw [pow_zero, Ideal.span_singleton_one]; exact Submodule.mem_top
  | succ n ih =>
    have h1 : f n z = 0 := by rw [← hred n z, hz, map_zero]
    obtain ⟨z', rfl⟩ := Ideal.mem_span_singleton'.1 (ih z h1)
    have h2 : (p : B (n + 1)) ^ n * f (n + 1) z' = 0 := by
      rw [map_mul, map_pow, map_natCast, mul_comm] at hz
      exact hz
    have h3 := hmul n _ h2
    rw [hr] at h3
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (hone z' h3)
    exact Ideal.mem_span_singleton'.2 ⟨c, by ring⟩
end GlobalTheory.CompanionTheory.PerfFil
