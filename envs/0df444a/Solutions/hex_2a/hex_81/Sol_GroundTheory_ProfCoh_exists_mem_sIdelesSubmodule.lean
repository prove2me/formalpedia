-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_mem_sIdelesSubmodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:02:14.793797+00:00
-- url     : https://prove2.me/submissions/ba3af5b7-e308-4726-b9cd-024b361214e6

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_74.hex_30.Def_GroundTheory_ProfiniteCohomology_ColimitUnion
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
omit [NumberField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution (a : ideleRep K L) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), a ∈ sIdelesSubmodule K L S := by
  have hfin : (below K '' {w : HeightOneSpectrum (𝓞 L) | ord w a.toMul ≠ 0}).Finite :=
    (Filter.eventually_cofinite.1 (eventually_ord_eq_zero a.toMul)).image _
  refine ⟨hfin.toFinset, fun w hw => ?_⟩
  by_contra h
  exact hw (by
    rw [mem_placesAbove, Set.Finite.coe_toFinset]
    exact ⟨w, h, rfl⟩)
end GroundTheory.ProfCoh
