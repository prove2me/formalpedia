-- Prove2me | solution 1 for UnitaryProducts.isLeast_spectralBottom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:24:06.834567+00:00
-- url     : https://prove2.me/submissions/329ab351-e8c8-45d4-8168-a8efd8249a40

module
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real NormedSpace Filter
noncomputable section
open UnitaryProducts
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution [NeZero d] {A : 𝕄} (hA : A.IsHermitian) :
    IsLeast (spectrum ℝ A) (spectralBottom A) := by
  let D := algebraMap ℝ 𝕄 ‖A‖-A
  have hD : IsSelfAdjoint D :=
    (show IsSelfAdjoint (algebraMap ℝ 𝕄 ‖A‖) from by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (show IsSelfAdjoint ‖A‖ from rfl).smul (show IsSelfAdjoint (1:𝕄) from by simp
        [isSelfAdjoint_iff])).sub
      (Matrix.isHermitian_iff_isSelfAdjoint.mp hA)
  have hnonneg : ∀ y ∈ spectrum ℝ D, 0≤y := by
    intro y hy
    rw [← spectrum.singleton_sub_eq] at hy
    obtain ⟨m,hm,x,hx,rfl⟩ := hy
    have hm' : m=‖A‖ := Set.mem_singleton_iff.mp hm
    rw [hm']
    exact sub_nonneg.mpr ((le_abs_self x).trans (spectrum.norm_le_norm_of_mem hx))
  have hmem : ‖D‖ ∈ spectrum ℝ D := by
    rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hD with h | h
    · exact h
    · have hz : ‖D‖=0 := le_antisymm (by linarith [hnonneg _ h]) (norm_nonneg _)
      simpa only [hz,neg_zero] using h
  have hbottom : spectralBottom A ∈ spectrum ℝ A := by
    rw [← spectrum.singleton_sub_eq] at hmem
    obtain ⟨m,hm,x,hx,he⟩ := hmem
    have hm' : m=‖A‖ := Set.mem_singleton_iff.mp hm
    have hx' : spectralBottom A = x := by
      dsimp [spectralBottom]
      dsimp [D] at he
      rw [hm'] at he
      linarith
    exact hx' ▸ hx
  refine ⟨hbottom,?_⟩
  intro x hx
  have hm : ‖A‖-x ∈ spectrum ℝ D := by
    rw [← spectrum.singleton_sub_eq]
    exact ⟨‖A‖,Set.mem_singleton _,x,hx,rfl⟩
  have hb : ‖A‖-x ≤ ‖D‖ := (le_abs_self _).trans (spectrum.norm_le_norm_of_mem hm)
  dsimp [spectralBottom]
  dsimp [D] at hb
  linarith
end UnitaryProducts
