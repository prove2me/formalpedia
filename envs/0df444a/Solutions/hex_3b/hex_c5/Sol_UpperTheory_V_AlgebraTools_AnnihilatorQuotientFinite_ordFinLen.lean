-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordFinLen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:30:57.590387+00:00
-- url     : https://prove2.me/submissions/16169ecc-e1b1-4e12-aac6-862c4783d5e0

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M], IsFiniteLength R M → ∀ (U : Module.End R M), ∃ (e : Module.End R M) (n : ℕ), (∀ I : Ideal R, IsOrdProj I U e) ∧ ∀ x, (U ^ n) (x - e x) = 0 := by
  intro R _ M _ _ hM U
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.1 hM
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_isCompl_ker_pow_range_pow U)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_iInf_range_pow_eq U)
  have hc := (hn (n + m) (by omega)).symm
  have hr : LinearMap.range (U ^ (n + m + 1)) = LinearMap.range (U ^ (n + m)) := by
    rw [← hm _ (by omega), ← hm _ (by omega)]
  set N := n + m
  let e : Module.End R M := Submodule.projection _ _ hc
  have he1 : ∀ x ∈ LinearMap.range (U ^ N), e x = x := fun x hx => Submodule.projection_apply_of_mem_left hc hx
  have he2 : ∀ x ∈ LinearMap.ker (U ^ N), e x = 0 := fun x hx => (Submodule.projection_apply_eq_zero_iff hc).2 hx
  have he3 : ∀ x, e x ∈ LinearMap.range (U ^ N) := fun x => Submodule.projection_apply_mem hc x
  have hcomm : ∀ y, U ((U ^ N) y) = (U ^ N) (U y) := fun y => LinearMap.congr_fun (Commute.self_pow U N).eq y
  have he4 : ∀ x, x - e x ∈ LinearMap.ker (U ^ N) := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top.ge (Submodule.mem_top (x := x)))
    rw [map_add, he1 a ha, he2 b hb]; simpa using hb
  have hre : LinearMap.range e = LinearMap.range (U ^ N) :=
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact he3 x) fun x hx => ⟨x, he1 x hx⟩
  have hU1 : ∀ x ∈ LinearMap.range (U ^ N), U x ∈ LinearMap.range (U ^ N) := by
    rintro _ ⟨y, rfl⟩; exact ⟨U y, (hcomm y).symm⟩
  have hU2 : ∀ x ∈ LinearMap.ker (U ^ N), U x ∈ LinearMap.ker (U ^ N) := by
    intro x hx; rw [LinearMap.mem_ker, ← hcomm, LinearMap.mem_ker.1 hx, map_zero]
  refine ⟨e, N, fun I => ⟨?_, ?_, ?_, fun k => ⟨N, fun x => ?_⟩⟩, he4⟩
  · ext x; exact he1 _ (he3 x)
  · ext x
    have h1 := he2 _ (hU2 _ (he4 x))
    rw [map_sub, map_sub, he1 _ (hU1 _ (he3 x)), sub_eq_zero] at h1
    exact h1.symm
  · rw [hre]
    refine ⟨hU1, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · obtain ⟨z, hz⟩ := sub_mem hx hy
      have h1 : x - y ∈ LinearMap.ker (U ^ (N + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, map_sub, hxy, sub_self, map_zero]
      have h2 : x - y ∈ LinearMap.range (U ^ (N + 1)) := hr.ge (sub_mem hx hy)
      exact sub_eq_zero.1 ((Submodule.disjoint_def.1 (hn (N + 1) (by omega)).disjoint) _ h1 h2)
    · obtain ⟨z, hz⟩ := hr.ge hx
      exact ⟨(U ^ N) z, ⟨z, rfl⟩, by rw [← hz, pow_succ', Module.End.mul_apply]⟩
  · rw [LinearMap.mem_ker.1 (he4 x)]; exact zero_mem _
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
