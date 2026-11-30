-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.sigA_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:01:04.42518+00:00
-- url     : https://prove2.me/submissions/1e1f29c1-93cd-4e73-aed8-666e60bb430f

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_79.hex_73.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sigA_tmul
import Theorems.hex_fd.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_star_intOE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution {a : I.E ⊗[I.F] Af I.F} (ha : a ∈ IntAf I.F I.E) : sigA I a ∈ IntAf I.F I.E := by
  have hsub : (Set.range (fun x : Formalism.UG.intOE I.E => (x : I.E) ⊗ₜ[I.F] (1 : Af I.F)) ∪
      Set.range (fun y : Formalism.UG.intAd I.F => (1 : I.E) ⊗ₜ[I.F] (y : Af I.F))) ⊆
      ((IntAf I.F I.E).comap (sigA I) : Set (I.E ⊗[I.F] Af I.F)) := by
    rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
    · show sigA I _ ∈ IntAf I.F I.E
      rw [sigA_tmul]
      exact Subring.subset_closure (Or.inl ⟨⟨star (x : I.E), star_intOE I x.2⟩, rfl⟩)
    · show sigA I _ ∈ IntAf I.F I.E
      rw [sigA_tmul, star_one]
      exact Subring.subset_closure (Or.inr ⟨y, rfl⟩)
  exact Subring.closure_le.2 hsub ha
end Formalism.L2.SG.Pf.unitaryCongruence
