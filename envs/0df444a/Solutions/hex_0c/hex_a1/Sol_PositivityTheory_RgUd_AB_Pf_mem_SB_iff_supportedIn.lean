-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Pf.mem_SB_iff_supportedIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:09:08.18683+00:00
-- url     : https://prove2.me/submissions/def34315-1ba9-4737-8bc2-73a110af1888

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_86.hex_82.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_LeviTransposeDistributions_BoundOneTwo
import Definitions.hex_d4.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_MemSBIffSupportedIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SplitWeil GlobalTheory.BZMir GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Pf
theorem _root_.solution {X : Type} [TopologicalSpace X] (f : X → ℂ) :
    f ∈ SB X ↔ f ∈ supportedIn (Set.univ : Set X) := by
  constructor
  · intro h
    exact ⟨h, Set.subset_univ _⟩
  · intro h
    exact h.1
end PositivityTheory.RgUd.AB.Pf
