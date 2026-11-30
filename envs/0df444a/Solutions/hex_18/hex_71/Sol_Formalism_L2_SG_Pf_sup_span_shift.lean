-- Prove2me | solution 1 for Formalism.L2.SG.Pf.sup_span_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:52:06.899357+00:00
-- url     : https://prove2.me/submissions/ac2740f6-63bd-462c-8c17-776bfc2278e9

import Mathlib
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.Saturated
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace Formalism.L2.SG.Pf
theorem _root_.solution {B : Submodule (𝓞 E) S.V} {v d : S.V} (hd : d ∈ B) :
    B ⊔ Submodule.span (𝓞 E) {v + d} = B ⊔ Submodule.span (𝓞 E) {v} := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.add_mem _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
      (Submodule.mem_sup_left hd)
  · refine sup_le le_sup_left ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    have h := Submodule.sub_mem _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (v + d)) :
        v + d ∈ B ⊔ Submodule.span (𝓞 E) {v + d})
      (Submodule.mem_sup_left hd : d ∈ B ⊔ Submodule.span (𝓞 E) {v + d})
    rwa [add_sub_cancel_right] at h
end Formalism.L2.SG.Pf
