-- Prove2me | solution 1 for GlobalTheory.SSListPf.split_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:46:18.982121+00:00
-- url     : https://prove2.me/submissions/1e7ae16b-e948-4d00-8628-523424f390f6

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleConstituentsCharpolyProduct
import Theorems.hex_58.hex_e5.Thm_GlobalTheory_SSListPf_charpoly_res_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSListPf
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial GlobalTheory.StringRepresentationDecomposition
open scoped Matrix
variable {Γ : Type} [Group Γ] {K : Type} [Field K]
namespace GlobalTheory.SSListPf
theorem _root_.solution {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Γ →* Module.End K V) (W : Submodule K V) (hW : AInv ρ W)
    (h1 : Split (resEnd ρ W hW)) (h2 : Split (quoEnd ρ W hW)) : Split ρ := by
  refine ⟨h1.choose ++ h2.choose, fun p hp => ?_, fun g => ?_⟩
  · rcases List.mem_append.mp hp with h | h
    · exact h1.choose_spec.1 p h
    · exact h2.choose_spec.1 p h
  · rw [List.map_append, List.prod_append, ← h1.choose_spec.2 g, ← h2.choose_spec.2 g]
    exact charpoly_res_quot (ρ g) W (hW g)
end GlobalTheory.SSListPf
