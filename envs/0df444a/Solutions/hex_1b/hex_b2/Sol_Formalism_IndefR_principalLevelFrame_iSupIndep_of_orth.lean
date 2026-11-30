-- Prove2me | solution 1 for Formalism.IndefR.principalLevelFrame.iSupIndep_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:48:35.770154+00:00
-- url     : https://prove2.me/submissions/1e460623-d3a8-4ffd-9d1d-51d2a03f9abc

import Definitions.hex_af.hex_c2.Def_Formalism_LocalToGlobal_IndefiniteReal_CompZeroOfOrth
import Definitions.hex_81.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_IsotInLeOfIntw
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame

section
variable {A : Type} [AddCommGroup A] [Module ℂ A] {C : Submodule ℂ A} {ip : A → A → ℂ}

theorem aux_right (hp : PeterssonHilbertSpace.IsHermPos C ip) (x : C) :
    ∃ f : C →ₗ[ℂ] ℂ, ∀ y : C, f y = ip x y := by
  refine ⟨{ toFun := fun y => ip x y, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro y y'
    have h := hp.add y y' x
    have h' := congrArg (starRingEnd ℂ) h
    rw [map_add] at h'
    have e1 : starRingEnd ℂ (ip ((y : A) + y') x) = ip x ((y + y' : C) : A) := hp.herm (y + y') x
    rw [e1, hp.herm y x, hp.herm y' x] at h'
    exact h'
  · intro s y
    have h := hp.smul s y x
    have h' := congrArg (starRingEnd ℂ) h
    rw [map_mul, Complex.conj_conj] at h'
    have e1 : starRingEnd ℂ (ip (s • (y : A)) x) = ip x ((s • y : C) : A) := hp.herm (s • y) x
    rw [e1, hp.herm y x] at h'
    exact h'

theorem aux_zero (hp : PeterssonHilbertSpace.IsHermPos C ip) (x : C) (h : ip x x = 0) : x = 0 := by
  by_contra hx
  have := hp.pos x hx
  rw [h] at this
  exact lt_irrefl _ this
end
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
open NumberField IsDedekindDomain
open Formalism.L2.Theta
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.principalLevelFrame
variable {A : Type} [AddCommGroup A] [Module ℂ A]
theorem _root_.solution {C : Submodule ℂ A} {ip : A → A → ℂ} (hp : PeterssonHilbertSpace.IsHermPos C ip) {ι : Type}
    (W : ι → Submodule ℂ C) (horth : ∀ i j, i ≠ j → ∀ x ∈ W i, ∀ y ∈ W j, ip x y = 0) : iSupIndep W  := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨f, hf⟩ := aux_right hp x
  have hle : (⨆ j, ⨆ _ : j ≠ i, W j) ≤ LinearMap.ker f := by
    refine iSup_le fun j => iSup_le fun hj => fun y hy => ?_
    rw [LinearMap.mem_ker, hf]
    exact horth i j hj.symm x hx y hy
  have := hle hx'
  rw [LinearMap.mem_ker, hf] at this
  exact aux_zero hp x this

