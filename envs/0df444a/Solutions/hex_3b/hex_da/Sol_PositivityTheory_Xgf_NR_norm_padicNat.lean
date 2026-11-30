-- Prove2me | solution 1 for PositivityTheory.Xgf.NR.norm_padicNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:42:46.747731+00:00
-- url     : https://prove2.me/submissions/39fd9e04-2145-470e-879b-4518a84f0aad

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_9b.hex_02.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RatProductFormula
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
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
open PositivityTheory.Xgf.NR
namespace PositivityTheory.Xgf.NR
theorem _root_.solution (p : Nat.Primes) (n : ℕ) : ‖(n : ℂ_[p])‖ = padicNorm p n := by
  haveI : Fact (p : ℕ).Prime := ⟨p.2⟩
  have : ((n : ℚ_[p]) : ℂ_[p]) = (n : ℂ_[p]) := by first | simp | norm_cast | exact map_natCast _ n
  rw [← this, PadicComplex.norm_extends', ← Rat.cast_natCast, Padic.eq_padicNorm]
end PositivityTheory.Xgf.NR
