-- Prove2me | solution 1 for WolfAreaLaw.freeEnergy_le_product_marginals
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T03:51:06.736865+00:00
-- url     : https://prove2.me/submissions/52ceb956-6373-4ef1-b21a-52457988ec28

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_6b.hex_a0.Def_WolfAreaLaw_thermalState
import Definitions.hex_a0.hex_a1.Def_WolfAreaLaw_freeEnergy
import Theorems.hex_89.hex_62.Thm_WolfAreaLaw_thermalState_minimizes_freeEnergy
import Theorems.hex_6d.hex_e9.Thm_WolfAreaLaw_thermalState_isDensityMatrix
import Theorems.hex_7e.hex_5b.Thm_PartialTraceState_isDensityMatrix_kronecker_marginals

open scoped Kronecker ComplexOrder Matrix
open QAlgorithms

theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (HA : Matrix A A ℂ) (HB : Matrix B B ℂ) (Hd : Matrix (A × B) (A × B) ℂ)
    (hHA : HA.IsHermitian) (hHB : HB.IsHermitian) (hHd : Hd.IsHermitian) (β : ℝ) (hβ : 0 < β) :
    let H := HA ⊗ₖ (1 : Matrix B B ℂ) + (1 : Matrix A A ℂ) ⊗ₖ HB + Hd
    let ρ := WolfAreaLaw.thermalState β H
    WolfAreaLaw.freeEnergy β H ρ ≤
      WolfAreaLaw.freeEnergy β H (QAlgorithms.traceRight ρ ⊗ₖ QAlgorithms.traceLeft ρ) := by
  intro H ρ
  have hH : H.IsHermitian := by
    refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) hHd
    · show (HA ⊗ₖ (1 : Matrix B B ℂ))ᴴ = HA ⊗ₖ (1 : Matrix B B ℂ)
      rw [Matrix.conjTranspose_kronecker, hHA.eq, Matrix.conjTranspose_one]
    · show ((1 : Matrix A A ℂ) ⊗ₖ HB)ᴴ = (1 : Matrix A A ℂ) ⊗ₖ HB
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hHB.eq]
  rcases isEmpty_or_nonempty (A × B) with hE | hNE
  · -- Zero-dimensional composite system: every trace vanishes, so both free energies are `0`.
    have hzero : ∀ N : Matrix (A × B) (A × B) ℂ, WolfAreaLaw.freeEnergy β H N = 0 := by
      intro N
      simp [WolfAreaLaw.freeEnergy, WolfAreaLaw.entropy, Matrix.trace, Finset.univ_eq_empty]
    linarith [hzero ρ, hzero (QAlgorithms.traceRight ρ ⊗ₖ QAlgorithms.traceLeft ρ)]
  · -- The product of the marginals of the thermal state is itself a state, so the Gibbs
    -- variational principle applies to it.
    exact WolfAreaLaw.thermalState_minimizes_freeEnergy H hH β hβ _
      (PartialTraceState.isDensityMatrix_kronecker_marginals
        (WolfAreaLaw.thermalState_isDensityMatrix H hH β))
