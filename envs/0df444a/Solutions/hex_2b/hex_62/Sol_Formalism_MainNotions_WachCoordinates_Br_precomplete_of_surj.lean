-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.Br.precomplete_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:04:01.586647+00:00
-- url     : https://prove2.me/submissions/d836bec2-ac5e-46ad-ae2d-c8dfc0cd1337

import Definitions.hex_85.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordHomMapTrace
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
variable {R : Type} [CommRing R] (J : Ideal R)
namespace Formalism.MainNotions.WachCoordinates.Br
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) [IsPrecomplete J M] : IsPrecomplete J N := by
  have hmap : ∀ m : ℕ, ∀ y ∈ (J ^ m • ⊤ : Submodule R N),
      ∃ x ∈ (J ^ m • ⊤ : Submodule R M), f x = y := by
    intro m y hy
    have hs : (J ^ m • ⊤ : Submodule R N) = (J ^ m • ⊤ : Submodule R M).map f := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hf]
    rw [hs] at hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    exact ⟨x, hx, rfl⟩
  have hmapsto : ∀ m : ℕ, ∀ x ∈ (J ^ m • ⊤ : Submodule R M), f x ∈ (J ^ m • ⊤ : Submodule R N) := by
    intro m x hx
    have hle : (J ^ m • ⊤ : Submodule R M).map f ≤ (J ^ m • ⊤ : Submodule R N) := by
      rw [Submodule.map_smul'']
      exact Submodule.smul_le.mpr fun r hr n _ => Submodule.smul_mem_smul hr Submodule.mem_top
    exact hle (Submodule.mem_map_of_mem hx)
  refine ⟨fun g hg => ?_⟩
  have hd : ∀ k : ℕ, ∃ d ∈ (J ^ k • ⊤ : Submodule R M), f d = g (k + 1) - g k := by
    intro k
    apply hmap
    have h1 := hg (Nat.le_succ k)
    rw [SModEq.sub_mem] at h1
    rw [← neg_sub]
    exact neg_mem h1
  choose d hdJ hdf using hd
  obtain ⟨x0, hx0⟩ := hf (g 0)
  obtain ⟨h, hh⟩ : ∃ h : ℕ → M, ∀ n, h n = x0 + ∑ k ∈ Finset.range n, d k := ⟨_, fun _ => rfl⟩
  have hfh : ∀ n, f (h n) = g n := by
    intro n
    induction n with
    | zero => rw [hh, Finset.sum_range_zero, add_zero, hx0]
    | succ n ih =>
      rw [hh, Finset.sum_range_succ, ← add_assoc, map_add, ← hh, ih, hdf]
      abel
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → h m ≡ h n [SMOD (J ^ m • ⊤ : Submodule R M)] := by
    intro m n hmn
    rw [SModEq.sub_mem, hh, hh, ← Finset.sum_range_add_sum_Ico d hmn]
    have hs : x0 + ∑ k ∈ Finset.range m, d k -
        (x0 + (∑ k ∈ Finset.range m, d k + ∑ k ∈ Finset.Ico m n, d k)) =
        -∑ k ∈ Finset.Ico m n, d k := by abel
    rw [hs]
    refine neg_mem (sum_mem fun k hk => ?_)
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.mp hk).1) (hdJ k)
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := J) h hcauchy
  refine ⟨f L, fun n => ?_⟩
  have h3 := hL n
  rw [SModEq.sub_mem] at h3 ⊢
  rw [← hfh n, ← map_sub]
  exact hmapsto n _ h3
end Formalism.MainNotions.WachCoordinates.Br
