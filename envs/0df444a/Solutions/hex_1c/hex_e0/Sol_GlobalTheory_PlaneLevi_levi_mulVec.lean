-- Prove2me | solution 1 for GlobalTheory.PlaneLevi.levi_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:09:12.891795+00:00
-- url     : https://prove2.me/submissions/a7a660b0-bc64-46a1-bd7e-3e6419f4a38b

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c6.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryScalingVector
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.PlaneLevi
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem solution (x y : Fin n → E) (s : E) (v : Fin n → E) :
    levi σ J x y s *ᵥ v = v + ((s - 1) * form σ J v y) • x + ((s⁻¹ - 1) * form σ J v x) • y := by
  simp only [levi, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  ext i
  simp only [form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    Matrix.vecMulVec_apply, dotProduct, Finset.mul_sum]
  have h1 : ∀ w : Fin n → E, ∑ k : Fin n, x i * w k * v k = (∑ k : Fin n, v k * w k) * x i := by
    intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∀ w : Fin n → E, ∑ k : Fin n, y i * w k * v k = (∑ k : Fin n, v k * w k) * y i := by
    intro w; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
  simp only [← Finset.mul_sum]
  rw [h1, h2]
  ring
