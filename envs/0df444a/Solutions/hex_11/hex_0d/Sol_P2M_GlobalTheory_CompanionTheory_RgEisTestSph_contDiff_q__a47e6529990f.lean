-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_RgEisTestSph_contDiff_q__a47e6529990f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:04:47.075917+00:00
-- url     : https://prove2.me/submissions/3ee39b56-5b11-473c-9a07-5a75bfd285d4

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Theorems.hex_ae.hex_51.Thm_GlobalTheory_CompanionTheory_RgEisTestSph_contDiff_normAtPlace_sq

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
theorem _root_.solution : ContDiff ℝ (∞) (q₀ (k := k)) := by
  unfold q₀
  exact ContDiff.sum (f := fun w u => normAtPlace w u ^ 2) (s := Finset.univ)
    fun w _ => contDiff_normAtPlace_sq w
end GlobalTheory.CompanionTheory.RgEisTestSph
