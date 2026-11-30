-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.normSq_U_of_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:25:36.784393+00:00
-- url     : https://prove2.me/submissions/b60ec3e2-d688-4be3-a75c-0c60fe4a686f

import Mathlib
import Definitions.hex_da.hex_9a.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_Statement
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Theorems.hex_1f.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_normSq_U_of_fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric MeasureTheory
open scoped Pointwise
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
theorem _root_.solution (T : Tor D) (La' : AddSubgroup (VC D N N')) (hL : FullLat La')
    (G : VC D N N' → ℂ) (hG : G ∈ ThSp D T La') (x : VC D N N') :
    normSq D T La' (U D T x G) = normSq D T La' G := by
  obtain ⟨hd, hs⟩ := hL
  haveI := hd
  haveI : Countable La' := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  haveI : DiscreteTopology (AddSubgroup.toIntSubmodule La') := hd
  haveI : IsZLattice ℝ (AddSubgroup.toIntSubmodule La') := ⟨hs⟩
  refine normSq_U_of_fd T La' ⟨_, ZLattice.isAddFundamentalDomain
    (Module.Free.chooseBasis ℤ (AddSubgroup.toIntSubmodule La')) volume⟩ G hG x
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
