-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Br.Conj.norm_aeval_monomial_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:11:36.850078+00:00
-- url     : https://prove2.me/submissions/18f3c99e-11e1-446c-95dc-8a975eb5b2a4

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_09.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingsConjugateOfUnits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Br GlobalTheory.CompanionTheory.Ar.Br.Conj
open UniformSpace Polynomial
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.CompanionTheory.Ar.Br.Conj
theorem _root_.solution (x : PadicAlgCl p) (n : ℕ) (r : ℚ) (c : ℚ_[p]) :
    ‖aeval x (monomial n r) - aeval x (monomial n c)‖ = ‖(r : ℚ_[p]) - c‖ * ‖x‖ ^ n := by
  rw [aeval_monomial, aeval_monomial, ← sub_mul, norm_mul, norm_pow,
    eq_ratCast (algebraMap ℚ (PadicAlgCl p)) r,
    ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)) r, ← map_sub, PadicAlgCl.norm_extends]
end GlobalTheory.CompanionTheory.Ar.Br.Conj
