-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.UnfoldGL.measurable_tsum_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:34:07.53294+00:00
-- url     : https://prove2.me/submissions/c60b40bc-7718-46e4-8111-32051b328c40

import Mathlib
import Definitions.hex_ef.hex_c2.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldSetup
import Definitions.hex_83.hex_9b.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function NumberField Filter Topology
open scoped ENNReal NNReal NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.UnfoldGL
open Reduction AutomorphicForm RightCosetSpace RankDecomp CuspidalSpectrum
namespace GroundTheory.Automorphic.GJGlobal.UnfoldGL
theorem _root_.solution {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {f : ι → α → ℂ} (hf : ∀ i, Measurable (f i)) (hs : ∀ x, Summable fun i => f i x) :
    Measurable fun x => ∑' i, f i x := by
  have hlim : Tendsto (fun s : Finset ι => fun x => ∑ i ∈ s, f i x) atTop
      (𝓝 fun x => ∑' i, f i x) :=
    tendsto_pi_nhds.2 fun x => (hs x).hasSum
  exact measurable_of_tendsto_metrizable' atTop (fun s => Finset.measurable_sum s fun i _ => hf i) hlim
end GroundTheory.Automorphic.GJGlobal.UnfoldGL
