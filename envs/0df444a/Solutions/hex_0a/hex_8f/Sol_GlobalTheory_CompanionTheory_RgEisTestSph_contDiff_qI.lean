-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgEisTestSph.contDiff_qI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:06:06.164295+00:00
-- url     : https://prove2.me/submissions/6ab06628-a74b-44cd-9b22-435e11effee6

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Theorems.hex_11.hex_0d.Thm_P2M_GlobalTheory_CompanionTheory_RgEisTestSph_contDiff_q__a47e6529990f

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
theorem _root_.solution {ι : Type} [Fintype ι] : ContDiff ℝ (∞) (qI (k := k) (ι := ι)) := by
  unfold qI
  apply ContDiff.sum
  intro i _
  have hi : ContDiff ℝ (∞) fun u : ι → mixedSpace k => u i := contDiff_apply ℝ (mixedSpace k) i
  exact (contDiff_q₀ (k := k)).comp hi
end GlobalTheory.CompanionTheory.RgEisTestSph
