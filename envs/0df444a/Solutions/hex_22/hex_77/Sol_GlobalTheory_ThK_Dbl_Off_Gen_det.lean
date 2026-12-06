-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Off.Gen.det
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:23:26.86158+00:00
-- url     : https://prove2.me/submissions/716e9a31-c9a7-45d8-8b2d-0bb86fcdfa38

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_e3.hex_70.Thm_GlobalTheory_ThK_Dbl_Off_Gen_cols
import Theorems.hex_7a.hex_71.Thm_GlobalTheory_ThK_Dbl_Off_Gen_fix
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_ThK_Dbl_Off_det_one
import Theorems.hex_bd.hex_ef.Thm_GlobalTheory_ThK_Dbl_Off_exists_gi
import Theorems.hex_c4.hex_c0.Thm_GlobalTheory_ThK_Dbl_Off_incM_one
import Theorems.hex_6f.hex_66.Thm_GlobalTheory_ThK_Dbl_Off_incM_sub
import Theorems.hex_48.hex_93.Thm_GlobalTheory_ThK_Dbl_incM_conj
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open GlobalTheory.ThK.Dbl.Off
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
variable {C : Matrix (Fin n) (Fin n) E} {m : UA σ Y.J}
theorem solution (h : Gen C m) (hC : Cᵀ * Y.J * C.map σ = 0) : (mat m).det = 1 := by
  obtain ⟨S, hS⟩ := exists_gi (Y.J * C.map σ)ᵀ
  obtain ⟨T, hT⟩ := exists_gi C
  set R := (Y.J * C.map σ)ᵀ with hR
  have r : ∀ P : Matrix (Fin n) (Fin n) E, Pᵀ * Y.J * C.map σ = (R * P)ᵀ := fun P => by simp [hR, Matrix.mul_assoc]
  have rC : R * C = 0 := transpose_eq_zero.1 (r C ▸ hC)
  obtain ⟨X, hX⟩ := h.cols (P := 1 - S * R) (by rw [r, Matrix.mul_sub, ← Matrix.mul_assoc, hS]; simp)
  have rm : incM F R * mat m = incM F R := by
    have e : (mat m)ᵀ * incM F Y.J * (mat m).map (cA σ) = incM F Y.J := m.2
    have : incM F R = (incM F Y.J * (incM F C).map (cA σ))ᵀ := by rw [incM_conj, ← incM_mul]; rfl
    rw [this, ← transpose_transpose (mat m), ← transpose_mul]
    nth_rw 1 [← h.fix]
    rw [show (mat m * incM F C).map (cA σ) = (mat m).map (cA σ) * (incM F C).map (cA σ) from Matrix.map_mul (f := (cA σ).toRingHom),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, e]
  have pm : incM F (1 - S * R) * (mat m - 1) = mat m - 1 := by
    rw [incM_sub, incM_one, incM_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_sub (incM F R), rm]; simp
  have pc : incM F (1 - S * R) * incM F C = incM F C := by
    rw [← incM_mul, Matrix.sub_mul, Matrix.mul_assoc, rC]; simp
  have e : (mat m - 1) * incM F (1 - S * R) = incM F C * X := by rw [Matrix.sub_mul, hX]; simp
  rw [← add_sub_cancel 1 (mat m), ← pm, det_one_add_mul_comm, e]
  refine det_one (Q := incM F (C * T)) (by rw [← Matrix.mul_assoc, ← incM_mul, hT]) ?_
  rw [incM_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc _ _ (incM F C), pc, Matrix.sub_mul, h.fix]; simp
