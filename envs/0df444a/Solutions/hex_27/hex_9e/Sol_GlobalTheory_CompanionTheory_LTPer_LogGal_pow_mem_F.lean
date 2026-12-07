-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogGal.pow_mem_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:01.449575+00:00
-- url     : https://prove2.me/submissions/853daa5c-5b0d-4d78-a571-ca2a9ba62910

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_57.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateSeriesCommuteLinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.LogGal
variable {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B}
namespace GlobalTheory.CompanionTheory.LTPer.LogGal
theorem _root_.solution (E : PerEnv S F ϖ) {x : B} (hx : x ∈ F 1) (k : ℕ) : x ^ k ∈ F k := by
  induction k with
  | zero => rw [E.top]; exact Submodule.mem_top
  | succ k ih =>
    rw [pow_succ]
    exact E.mul_le k 1 (Ideal.mul_mem_mul ih hx)
end GlobalTheory.CompanionTheory.LTPer.LogGal
