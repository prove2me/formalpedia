-- Prove2me | solution 1 for GlobalTheory.T.rational_heisenberg_center_exists
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:15:04.698825+00:00
-- url     : https://prove2.me/submissions/1edcc666-a663-4c63-9dc5-8784b1d4187b

import Mathlib
import Definitions.hex_f1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExists
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_dd.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalHeisenbergCenterExistsStatement
import Theorems.hex_5b.hex_f2.Thm_GlobalTheory_LiftCentral_basQ_isUnit
import Theorems.hex_51.hex_af.Thm_GlobalTheory_LiftCentral_heis_map
import Theorems.hex_d3.hex_33.Thm_GlobalTheory_LiftCentral_trv_mul
import Theorems.hex_01.hex_6e.Thm_GlobalTheory_LiftCentral_trv_mul_basQ
import Theorems.hex_55.hex_e9.Thm_GlobalTheory_LiftCentral_trv_unitary
import Theorems.hex_54.hex_69.Thm_GlobalTheory_LiftCentral_trv_zero
import Theorems.hex_7a.hex_5e.Thm_P2M_GlobalTheory_LiftCentral_cA_inclR__14c9e58b6f65
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
namespace GlobalTheory.LiftCentral
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem exists_rat_heis_center : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ f : E, σ f = f → ∃ γ ∈ ratU σ W.J, crd H γ = Heisenberg₂ 0 0 (inclR (F := F) (AF F) f) := by
  intro F E _ _ _ _ _ σ hσ B m W r s hW W₁ H i₀ i₁ hH f hf
  have hxx : form σ W.J H.x H.x = 0 := hH.xx
  let g : GL (Fin (m + 2)) E := ⟨trv σ W.J H.x f, trv σ W.J H.x (-f),
    by rw [trv_mul hxx, add_neg_cancel, trv_zero], by rw [trv_mul hxx, neg_add_cancel, trv_zero]⟩
  have hg : (g : Matrix (Fin (m + 2)) (Fin (m + 2)) E)ᵀ * W.J * (g : Matrix (Fin (m + 2)) (Fin (m + 2)) E).map σ = W.J :=
    trv_unitary hσ hW.skew hxx hf
  let γ : UA σ W.J := ⟨Matrix.GeneralLinearGroup.map (inclR (F := F) (AF F)) g, by
    show ((g : Matrix (Fin (m + 2)) (Fin (m + 2)) E).map (inclR (F := F) (AF F)))ᵀ * W.J.map (inclR (F := F) (AF F)) *
      ((g : Matrix (Fin (m + 2)) (Fin (m + 2)) E).map (inclR (F := F) (AF F))).map (cA σ) = W.J.map (inclR (F := F) (AF F))
    rw [Matrix.map_map, show (cA σ ∘ inclR (F := F) (AF F)) = inclR (F := F) (AF F) ∘ σ from funext (cA_inclR' σ),
      ← Matrix.map_map, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hg]⟩
  have hmat : mat γ = (trv σ W.J H.x f).map (inclR (F := F) (AF F)) := rfl
  refine ⟨γ, Subgroup.mem_subgroupOf.2 ⟨g, rfl⟩, ?_⟩
  have hP : IsUnit (incM F (basQ H)).det := by
    rw [incM, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (basQ_isUnit hW hH)).map _
  have key : mat γ * incM F (basQ H) = incM F (basQ H) * incM F ((Heisenberg₂ 0 0 f).submatrix (ixE m) (ixE m)) := by
    rw [hmat, incM, incM, ← Matrix.map_mul, ← Matrix.map_mul, trv_mul_basQ hσ hW hH]
  unfold crd
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP, Matrix.one_mul]
  have h0 : (0 : Fin m → AE F E) = fun k => inclR (F := F) (AF F) ((0 : Fin m → E) k) := by ext; simp
  rw [h0, ← heis_map (inclR (F := F) (AF F)) 0 0 f]
  ext i j
  simp [incM]
end GlobalTheory.LiftCentral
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), (∀ e, σ (σ e) = e) → ∀ (B : Base F E) {m : ℕ} (W : Spc F E (m + 2)) (r s : ℕ), W.IsSkew σ B r s →
    ∀ (W₁ : Spc F E m) (H : Plane E (m + 2) m) (i₀ i₁ : ℕ), H.IsAdapted σ B W W₁ i₀ i₁ → ∀ f : E, σ f = f → ∃ γ ∈ ratU σ W.J, crd H γ = Heisenberg₂ 0 0 (inclR (F := F) (AF F) f) := by
  first | exact @GlobalTheory.LiftCentral.exists_rat_heis_center | exact GlobalTheory.LiftCentral.exists_rat_heis_center | (intros; apply GlobalTheory.LiftCentral.exists_rat_heis_center <;> assumption)
