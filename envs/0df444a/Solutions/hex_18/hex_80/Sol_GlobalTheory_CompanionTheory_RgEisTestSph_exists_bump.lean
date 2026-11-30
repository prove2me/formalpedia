-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisTestSph.exists_bump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:03:18.181138+00:00
-- url     : https://prove2.me/submissions/801a590a-c64c-4ffc-bfd3-d2fee3622bdc

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap ContDiff Classical nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisTestSph
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix PositivityTheory.RgEis
variable {k : Type} [Field k] [NumberField k]
namespace GlobalTheory.CompanionTheory.RgEisTestSph
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (q : E → ℝ) (hq : ContDiff ℝ (∞) q) (hb : ∀ c, Bornology.IsBounded {x | q x ≤ c}) (c : ℝ) :
    ∃ f : 𝓢(E, ℂ), ∀ x, f x = (Real.smoothTransition (c - q x) : ℂ) := by
  have hf : ContDiff ℝ (∞) (fun x => ((Real.smoothTransition (c - q x) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp (contDiff_const.sub hq))
  have hs : HasCompactSupport (fun x => ((Real.smoothTransition (c - q x) : ℝ) : ℂ)) := by
    refine HasCompactSupport.intro (hb c).isCompact_closure fun x hx => ?_
    have hx' : c < q x := by
      by_contra hle
      exact hx (subset_closure (not_lt.mp hle))
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), Complex.ofReal_zero]
  exact ⟨hs.toSchwartzMap hf, fun x => rfl⟩
end GlobalTheory.CompanionTheory.RgEisTestSph
