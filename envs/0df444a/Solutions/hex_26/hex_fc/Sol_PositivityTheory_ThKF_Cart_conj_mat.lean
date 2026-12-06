-- Prove2me | solution 1 for PositivityTheory.ThKF.Cart.conj_mat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:43:08.512605+00:00
-- url     : https://prove2.me/submissions/f4764a5b-0692-4932-bc1b-480e32542aaf

import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Definitions.hex_c8.hex_45.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanA
import Theorems.hex_22.hex_37.Thm_PositivityTheory_RL_frameEx
import Theorems.hex_96.hex_96.Thm_PositivityTheory_ThKF_Cart_frame_inv
import Theorems.hex_33.hex_75.Thm_PositivityTheory_ThKF_Cart_map_star_mul
import Theorems.hex_4c.hex_68.Thm_PositivityTheory_ThKF_Cart_map_star_one
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.ThKF PositivityTheory.ThKF.Cart
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]
theorem solution {n r s : ℕ} {M θ θ₂ : Matrix (Fin n) (Fin n) ℂ} (h : HasSig M r s) (h1 : IsCartan M θ) (h2 : IsCartan M θ₂) :
    ∃ g g' : Matrix (Fin n) (Fin n) ℂ, g * g' = 1 ∧ gᵀ * M * g.map star = M ∧ g * θ₂ = θ * g := by
  obtain ⟨A, hA, eA⟩ := PositivityTheory.RL.frameEx n r s M θ h h1
  obtain ⟨C, hC, eC⟩ := PositivityTheory.RL.frameEx n r s M θ₂ h h2
  obtain ⟨A', a1, -⟩ := frame_inv hA
  obtain ⟨C', c1, c2⟩ := frame_inv hC
  refine ⟨A * C', C * A', ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C', c2, Matrix.one_mul, a1]
  · calc (A * C')ᵀ * M * (A * C').map star = C'ᵀ * (Aᵀ * M * A.map star) * C'.map star := by
          simp only [Matrix.transpose_mul, map_star_mul, Matrix.mul_assoc]
      _ = (C * C')ᵀ * M * (C * C').map star := by
          rw [hA.1, ← hC.1]
          simp only [Matrix.transpose_mul, map_star_mul, Matrix.mul_assoc]
      _ = M := by rw [c1, map_star_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  · have e : θ₂ = C * Jm r s * C' := by rw [← eC, Matrix.mul_assoc, c1, Matrix.mul_one]
    rw [← Matrix.mul_assoc θ, eA, e]
    calc A * C' * (C * Jm r s * C') = A * (C' * C) * Jm r s * C' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [c2, Matrix.mul_one]
