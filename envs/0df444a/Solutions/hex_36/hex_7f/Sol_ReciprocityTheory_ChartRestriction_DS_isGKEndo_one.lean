-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isGKEndo_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T07:58:24.049881+00:00
-- url     : https://prove2.me/submissions/3479ef79-2f56-49f9-867e-bcebd42e7f22

import Definitions.hex_ca.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Resolvent
import Definitions.hex_16.hex_6e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Residue
import Definitions.hex_38.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOne
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D : Submodule ℂ H}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H))
    (E : Fin n → Fin n → Module.End ℂ D) (S : Submodule ℂ D) : IsGKEndo dual ε σ E S 1 := by
  refine ⟨fun f hf => hf, fun a b f _ => rfl, fun k _ f _ f' _ h => h⟩
end ReciprocityTheory.ChartRestriction.DS
