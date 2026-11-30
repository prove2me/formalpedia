-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_gHtupW_bdb483b88033
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:28:21.330841+00:00
-- url     : https://prove2.me/submissions/31b8c75f-c095-43d1-a2d4-2de9f61e9c87

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_9e.hex_0e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GPlacesExampleNatAct
import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution (p : ℕ) (L : (emptyPlaces p).Tup) :
    (emptyPlaces p).HtupW L = Submodule.span ℤ_[3] {(1 : (emptyPlaces p).Xsp)} := by
  unfold Places.HtupW Places.tenV
  congr 1
  ext X
  constructor
  · rintro ⟨F, -, rfl⟩
    exact Finset.prod_eq_one (fun v _ => v.elim0)
  · intro h
    exact ⟨fun v => v.elim0, fun v => v.elim0, by
      rw [Set.mem_singleton_iff.mp h]; exact (Finset.prod_eq_one (fun v _ => v.elim0)).symm⟩
end Formalism.BasicNotions.Examples₂.ND
