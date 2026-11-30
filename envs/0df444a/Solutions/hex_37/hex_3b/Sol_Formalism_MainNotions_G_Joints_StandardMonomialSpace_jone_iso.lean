-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.jone_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:04:22.433728+00:00
-- url     : https://prove2.me/submissions/3eb2d30b-3367-45c3-b373-e86a6ee4f42e

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Theorems.hex_a9.hex_2a.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_umon
import Theorems.hex_77.hex_20.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_jone_wt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.CovariantDegrees
variable {Fd : Type} [Field Fd] {N m k : ℕ}
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution [CharZero Fd] (LL : Letters (Fin N)) (S : Set (Fin N)) (e : Fin m → Fin k)
    (he : Function.Injective e) (lam : Fin m → ℤ) (x : MvPolynomial (Fin N × Fin k) Fd)
    (hx : x ∈ isoSub (glOpsE Fd LL S e) lam) : x.IsWeightedHomogeneous (jone_w LL S e) (∑ a, lam a) := by
  rw [← mem_weightedHomogeneousSubmodule]
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact jone_umon LL S e _ u hu v (jone_wt LL S e he lam v hv.2.1)
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
