-- Prove2me | Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:13:53.562048+00:00
-- url     : https://prove2.me/theorems/66362d56-d28e-5bb3-ad38-5694e0fc294c
-- title:
--   Pj Cong
-- statement:
--   Definitions and structural lemmas for Pj Cong, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/PjCong.lean

import Mathlib
import Definitions.hex_f4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_MpOfIsomProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.AprimeInfW
open MeasureTheory Matrix
def liftL {Z E X : Type} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup E] [Module ℝ E] [AddCommGroup X]
    [Module ℝ X] (L : E →ₗ[ℝ] X) (hL : Function.Injective L) (Ξ : Z →ₗ[ℝ] X) (h : ∀ z, ∃ x, L x = Ξ z) :
    Z →ₗ[ℝ] E :=
  (LinearEquiv.ofInjective L hL).symm.toLinearMap ∘ₗ
    Ξ.codRestrict (LinearMap.range L) (fun z => by obtain ⟨x, hx⟩ := h z; exact ⟨x, hx⟩)
theorem inj_of_frob {ι p q : Type} [Fintype ι] [Fintype p] [Fintype q]
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] Matrix p q ℂ) (hn : ∀ t, ∑ i, ∑ j, ‖L t i j‖ ^ 2 = ‖t‖ ^ 2) :
    Function.Injective L := by
  refine (injective_iff_map_eq_zero L).mpr ?_
  intro t ht
  have h := hn t
  rw [ht] at h
  simp only [Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  have h2 : ‖t‖ ^ 2 = 0 := h.symm
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h2)
def congL {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ where
  toFun M := Bᴴ * M * B
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by simp
theorem congL_herm {m : ℕ} (B M : Matrix (Fin m) (Fin m) ℂ) (hM : Mᴴ = M) : (congL B M)ᴴ = congL B M := by
  show (Bᴴ * M * B)ᴴ = Bᴴ * M * B
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hM,
    Matrix.mul_assoc]
def congH {m : ℕ} {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
    (hH : ∀ t, (H t)ᴴ = H t) (hn : ∀ t, ∑ i, ∑ j, ‖H t i j‖ ^ 2 = ‖t‖ ^ 2)
    (hs : ∀ M : Matrix (Fin m) (Fin m) ℂ, Mᴴ = M → ∃ t, H t = M) (B : Matrix (Fin m) (Fin m) ℂ) :
    EuclideanSpace ℝ η →ₗ[ℝ] EuclideanSpace ℝ η :=
  liftL H (inj_of_frob H hn) (congL B ∘ₗ H) (fun s => hs _ (congL_herm B _ (hH s)))


