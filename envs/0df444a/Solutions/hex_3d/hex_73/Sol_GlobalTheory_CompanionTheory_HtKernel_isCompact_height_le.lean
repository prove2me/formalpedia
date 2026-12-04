-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HtKernel.isCompact_height_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:18:06.941497+00:00
-- url     : https://prove2.me/submissions/db5f20b7-6cdc-4461-b133-e33e5b2d3647

import Mathlib
import Definitions.hex_51.hex_8d.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_SelmerRankBoundLaurent
import Definitions.hex_5b.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIntegralGLOfLocHeightLt
import Theorems.hex_1f.hex_52.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_locHeight_le
import Theorems.hex_b5.hex_7e.Thm_GlobalTheory_CompanionTheory_HtKernel_isCompact_restricted
import Theorems.hex_33.hex_da.Thm_GlobalTheory_CompanionTheory_HtKernel_continuous_height
import Theorems.hex_55.hex_e3.Thm_GlobalTheory_CompanionTheory_HtKernel_mem_integralGL_of_locHeight_lt
import Theorems.hex_36.hex_b5.Thm_GlobalTheory_CompanionTheory_HtKernel_locHeight_infAt_le_height
import Theorems.hex_17.hex_10.Thm_GlobalTheory_CompanionTheory_HtKernel_locHeight_finAt_le_height
import Theorems.hex_49.hex_96.Thm_GlobalTheory_CompanionTheory_HtKernel_eventually_lt_absNorm
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Topology
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HtKernel
open AutomorphicForm
variable (K : Type) [Field K] [NumberField K] (n : ℕ)
attribute [local instance] properSpace_adic
namespace GlobalTheory.CompanionTheory.HtKernel
theorem _root_.solution (Y : ℝ) : IsCompact {g : AdelicGLn.AdelicGL K n | AutomorphicForm.height g ≤ Y} := by
  have hM := isCompact_restricted
    (A := fun v : HeightOneSpectrum (𝓞 K) => (GLnLocal.integralGL (v.adicCompletion K) n : Set (GL (Fin n) (v.adicCompletion K))))
    (fun v => {h : GL (Fin n) (v.adicCompletion K) | locHeight h ≤ Y})
    (fun v => isCompact_locHeight_le Y)
    ((eventually_lt_absNorm K Y).mono fun v hv h hh => mem_integralGL_of_locHeight_lt K n (lt_of_le_of_lt hh hv))
  have hI : IsCompact (Set.pi Set.univ fun w : InfinitePlace K => {h : GL (Fin n) w.Completion | locHeight h ≤ Y}) :=
    isCompact_univ_pi fun w => isCompact_locHeight_le Y
  have hW := (AdelicGLn.restrictedProductEquiv K n).toHomeomorph.isCompact_preimage.2 (hI.prod hM)
  refine hW.of_isClosed_subset (isClosed_Iic.preimage (continuous_height K n) : IsClosed ((fun g : AdelicGLn.AdelicGL K n => AutomorphicForm.height g) ⁻¹' Set.Iic Y)) ?_
  intro g hg
  exact ⟨fun w _ => (locHeight_infAt_le_height K n g w).trans hg, fun v => (locHeight_finAt_le_height K n g v).trans hg⟩
end GlobalTheory.CompanionTheory.HtKernel
