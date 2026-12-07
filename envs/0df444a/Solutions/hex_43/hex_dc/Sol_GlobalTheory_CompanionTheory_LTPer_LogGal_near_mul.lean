-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LTPer.LogGal.near_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:00.237537+00:00
-- url     : https://prove2.me/submissions/1c783bc5-d557-4ddd-a21a-ff1e85174018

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
theorem _root_.solution {J : Ideal B} {m : ℕ} {x a : B} (ha : a ∈ S) (hx : Near S ϖ J m x) :
    Near S ϖ J m (a * x) := by
  obtain ⟨s, hs, hx⟩ := hx
  refine ⟨a * s, S.mul_mem ha hs, ?_⟩
  have e : a * x - ϖ ^ m * (a * s) = a * (x - ϖ ^ m * s) := by ring
  rw [e]
  exact J.mul_mem_left a hx
end GlobalTheory.CompanionTheory.LTPer.LogGal
