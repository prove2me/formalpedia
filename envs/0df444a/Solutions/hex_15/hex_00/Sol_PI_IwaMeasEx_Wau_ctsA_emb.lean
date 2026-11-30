-- Prove2me | solution 1 for PI.IwaMeasEx.Wau.ctsA_emb
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T02:30:38.455646+00:00
-- url     : https://prove2.me/submissions/d6f193bc-21a7-4c99-a44c-deec76465d41

import Definitions.hex_84.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwaStmt
import Definitions.hex_d4.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdeleRing
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open PI.IwaMeasEx.Wau IsDedekindDomain NumberField
open scoped TensorProduct
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Wau
open scoped TensorProduct
variable {F E B : Type} [Field F] [Field E] [Algebra F E] [CommRing B] [Algebra F B]
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
variable [TopologicalSpace B] [IsTopologicalRing B]
variable {b}
variable {X : Type*} [TopologicalSpace X]
theorem _root_.solution {g : X → ι → B} (hg : Continuous g) : CtsA b (fun x => emb b (g x))  := by
  unfold PI.IwaMeasEx.Wau.CtsA
  have h : ∀ c : ι → B, coord b (emb b c) = c := by
    intro c
    unfold PI.IwaMeasEx.Wau.emb PI.IwaMeasEx.Wau.coord
    funext k
    rw [map_sum, Finset.sum_apply]
    simp only [TensorProduct.lift.tmul, LinearMap.mk₂_apply, Module.Basis.repr_self]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  simp only [h]
  exact hg

