-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Off.par_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:11:02.811719+00:00
-- url     : https://prove2.me/submissions/e7d195b2-4e67-4c40-a2b7-801e790b9c14

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_40.hex_47.Thm_GlobalTheory_ThK_Dbl_isPar_iff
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
variable {γ x : G2 σ Y} {A B : Matrix (Fin n) (Fin n) (AE F E)}
theorem solution (h : mat2 γ⁻¹ * dC n (AE F E) = fromRows A B) (hx : IsEmb 1 m x) {t : GL (Fin n) (AE F E)} :
    IsPar (γ * x * γ⁻¹) t ↔ A * t.1 = A ∧ B * t.1 = mat m * B := by
  have l : ∀ {M N : Matrix (Fin n ⊕ Fin n) (Fin n) (AE F E)}, mat2 γ * M = N ↔ M = mat2 γ⁻¹ * N := fun {M N} =>
    ⟨fun h => by rw [← h, ← Matrix.mul_assoc, show mat2 γ⁻¹ * mat2 γ = 1 from γ.1.inv_mul, Matrix.one_mul],
      fun h => by rw [h, ← Matrix.mul_assoc, show mat2 γ * mat2 γ⁻¹ = 1 from γ.1.mul_inv, Matrix.one_mul]⟩
  rw [isPar_iff, show mat2 (γ * x * γ⁻¹) = mat2 γ * mat2 x * mat2 γ⁻¹ from rfl, Matrix.mul_assoc, Matrix.mul_assoc, l, h,
    ← Matrix.mul_assoc, h, hx, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, show mat (1 : UA σ Y.J) = 1 from rfl]
  simp [eq_comm]
