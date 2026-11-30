-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.GlueK.Hq_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:24:45.955469+00:00
-- url     : https://prove2.me/submissions/74bdca63-a091-4989-8a45-318d35de1c42

import Definitions.hex_6c.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_Arith
import Definitions.hex_62.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PGlueK
import Theorems.hex_8e.hex_45.Thm_PositivityTheory_KB_SpectralGap_GlueK_coe_qel
import Theorems.hex_bc.hex_a6.Thm_PositivityTheory_KB_SpectralGap_GlueK_mem_Hq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.GlueK
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
namespace PositivityTheory.KB.SpectralGap.GlueK
theorem _root_.solution (π : 𝓞 L) (hπ : π ≠ 0) (hN : 0 < N) (γ : Gm L N) :
    ∃ a, γ * (Matrix.SpecialLinearGroup.toGL a)⁻¹ ∈ Hq L N π hπ := by
  let i0 : Fin N := ⟨0, hN⟩
  let u : (𝓞 L)ˣ := GeneralLinearGroup.det γ
  let du : Fin N → 𝓞 L := Function.update 1 i0 (u : 𝓞 L)
  let dv : Fin N → 𝓞 L := Function.update 1 i0 ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L)
  have h1 : ∀ i, du i * dv i = 1 := by
    intro i
    by_cases hi : i = i0
    · subst hi; simp [du, dv]
    · simp [du, dv, hi]
  have h2 : ∀ i, dv i * du i = 1 := fun i => by rw [mul_comm]; exact h1 i
  let h : Gm L N := ⟨diagonal du, diagonal dv,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact h1 i,
    by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact h2 i⟩
  have hdeth : (h : Matrix (Fin N) (Fin N) (𝓞 L)).det = u := by
    show (diagonal du).det = u
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp
  have hdet : ((h⁻¹ * γ : Gm L N) : Matrix (Fin N) (Fin N) (𝓞 L)).det = 1 := by
    have := congrArg (fun x : (𝓞 L)ˣ => (x : 𝓞 L)) (map_mul (GeneralLinearGroup.det) h⁻¹ γ)
    simp only [map_inv, Units.val_mul] at this
    rw [← GeneralLinearGroup.val_det_apply, this]
    have e1 : ((GeneralLinearGroup.det h : (𝓞 L)ˣ) : 𝓞 L) = u := by
      rw [GeneralLinearGroup.val_det_apply, hdeth]
    have e2 : GeneralLinearGroup.det h = u := Units.ext e1
    rw [e2]
    exact Units.inv_mul u
  refine ⟨⟨_, hdet⟩, ?_⟩
  have hg : Matrix.SpecialLinearGroup.toGL ⟨_, hdet⟩ = h⁻¹ * γ := Units.ext rfl
  rw [hg, _root_.mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  rw [mem_Hq_iff]
  refine ⟨h, Units.ext ?_⟩
  simp only [GeneralLinearGroup.coe_mul, coe_qel]
  have hK : ((toK L N h : GK L N) : Matrix (Fin N) (Fin N) L) = diagonal fun i => algebraMap (𝓞 L) L (du i) := by
    show (diagonal du).map (algebraMap (𝓞 L) L) = _
    rw [diagonal_map (map_zero _)]
  rw [hK]
  unfold dg
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  rw [mul_comm]
end PositivityTheory.KB.SpectralGap.GlueK
