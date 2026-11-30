-- Prove2me | solution 1 for PositivityTheory.RgUd.AB.Pf.mem_supportedIn_univ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:09:10.115536+00:00
-- url     : https://prove2.me/submissions/c928e8a5-4e39-4f65-bfc4-5225985ffc17

import Definitions.hex_a3.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_PhiIndep
import Definitions.hex_0c.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_IsLocallyConstantIndicatorOne
import Theorems.hex_a5.hex_e2.Thm_PositivityTheory_RgUd_AB_Pf_mem_supportedIn_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitWeil.FourierPi GlobalTheory.BZMir GroundTheory.Automorphic.Whittaker
  GlobalTheory.SplitDict
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.AB PositivityTheory.RgUd.AB.Pf
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.AB.Pf
theorem _root_.solution {X : Type*} [TopologicalSpace X] {f : X → ℂ} :
    f ∈ supportedIn (Set.univ : Set X) ↔ f ∈ SB X := by
  rw [mem_supportedIn_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, Set.subset_univ _⟩⟩
end PositivityTheory.RgUd.AB.Pf
