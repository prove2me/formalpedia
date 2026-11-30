-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.multilinear_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:00:39.010882+00:00
-- url     : https://prove2.me/submissions/2c735b46-72df-48db-b272-b539265df2ba

import Mathlib
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.DetMod
namespace GlobalTheory.CompanionTheory.Ar.Cmp.DetMod
theorem _root_.solution {O V W ι : Type*} [CommRing O] [AddCommGroup V] [Module O V]
    [AddCommGroup W] [Module O W] [Fintype ι] [DecidableEq ι]
    (f : MultilinearMap O (fun _ : ι => V) W) (Λ : Submodule O V) (I : Submodule O W)
    (𝔞 : Ideal O) (hI : ∀ z : ι → V, (∀ i, z i ∈ Λ) → f z ∈ I)
    (x y : ι → V) (hx : ∀ i, x i ∈ Λ) (hxy : ∀ i, y i - x i ∈ 𝔞 • Λ) :
    f y - f x ∈ 𝔞 • I := by
  have hy : ∀ i, y i ∈ Λ := fun i => by
    have h1 : y i - x i ∈ Λ := Submodule.smul_le_right (hxy i)
    simpa using Λ.add_mem h1 (hx i)
  have hupd : ∀ (z : ι → V), (∀ i, z i ∈ Λ) → ∀ i, ∀ w ∈ 𝔞 • Λ,
      f (Function.update z i w) ∈ 𝔞 • I := by
    intro z hz i w hw
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro r hr n hn
      rw [f.map_update_smul]
      refine Submodule.smul_mem_smul hr (hI _ fun j => ?_)
      by_cases h : j = i
      · subst h; simpa using hn
      · simpa [Function.update_of_ne h] using hz j
    · intro a b ha hb
      rw [f.map_update_add]
      exact Submodule.add_mem _ ha hb
  have key : ∀ s : Finset ι, f (s.piecewise y x) - f x ∈ 𝔞 • I := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih =>
      have hz : ∀ j, s.piecewise y x j ∈ Λ := fun j => by
        by_cases h : j ∈ s
        · simpa [h] using hy j
        · simpa [h] using hx j
      have h1 := hupd _ hz i _ (hxy i)
      rw [f.map_update_sub] at h1
      have h2 : Function.update (s.piecewise y x) i (x i) = s.piecewise y x := by
        rw [Function.update_eq_self_iff]; simp [his]
      rw [h2] at h1
      rw [Finset.piecewise_insert]
      simpa using Submodule.add_mem _ h1 ih
  simpa using key Finset.univ
end GlobalTheory.CompanionTheory.Ar.Cmp.DetMod
