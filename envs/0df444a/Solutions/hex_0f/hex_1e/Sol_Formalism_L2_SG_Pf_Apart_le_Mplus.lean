-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Apart_le_Mplus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:39:41.988605+00:00
-- url     : https://prove2.me/submissions/19426890-6304-4df1-a3ce-8315b6805918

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
variable {g : ℕ} {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {F' : LFlag S r T'}
namespace Formalism.L2.SG.Pf
theorem _root_.solution (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) : Apart Λ F ≤ Mplus Λ g F F' ξ := by
  refine sup_le (fun v hv => Submodule.subset_span (Or.inl (Or.inl hv))) ?_
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.subset_span (Or.inl (Or.inr rfl))
end Formalism.L2.SG.Pf
