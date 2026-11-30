-- Prove2me | Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyBaseChangeExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyBaseChangeExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T13:05:53.536909+00:00
-- url     : https://prove2.me/theorems/8cbae5ae-6633-59ab-bdab-3f62327e1ccd
-- title:
--   Hermitian Family Base Change Exists
-- statement:
--   Definitions and structural lemmas for Hermitian Family Base Change Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianFamilyBaseChangeExists.lean

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul


set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.HermExt
open Matrix
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {m : ℕ}
def stdGram (h : HermFam K (Fin m → K)) (σ : K' →+* ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => h.form (σ.comp (algebraMap K K')) (Pi.single i 1) (Pi.single j 1)
theorem stdGram_posDef (h : HermFam K (Fin m → K)) (σ : K' →+* ℂ) : (stdGram h σ).PosDef := by
  have := h.posDef (σ.comp (algebraMap K K')) m (fun i => Pi.single i 1)
    (by
      have hb := (Pi.basisFun K (Fin m)).linearIndependent
      rwa [show ⇑(Pi.basisFun K (Fin m)) = fun i => Pi.single i 1 from funext (Pi.basisFun_apply K (Fin m))] at hb)
  exact this
def extForm (h : HermFam K (Fin m → K)) (σ : K' →+* ℂ) (x y : Fin m → K') : ℂ :=
  star (fun i => σ (x i)) ⬝ᵥ (stdGram h σ *ᵥ fun i => σ (y i))
theorem extForm_gram (h : HermFam K (Fin m → K)) (σ : K' →+* ℂ) {n : ℕ} (v : Fin n → Fin m → K') :
    (Matrix.of fun k l => extForm h σ (v k) (v l)) =
      (Matrix.of fun i k => σ (v k i))ᴴ * stdGram h σ * Matrix.of fun i k => σ (v k i) := by
  ext k l
  simp only [extForm, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
    Pi.star_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
def extFam (h : HermFam K (Fin m → K)) : HermFam K' (Fin m → K') where
  form := extForm h
  add_right σ x y z := by
    simp only [extForm, Pi.add_apply, map_add]
    rw [show (fun i => σ (y i) + σ (z i)) = (fun i => σ (y i)) + fun i => σ (z i) from rfl,
      Matrix.mulVec_add, dotProduct_add]
  smul_right σ a x y := by
    simp only [extForm, Pi.smul_apply, smul_eq_mul, map_mul]
    rw [show (fun i => σ a * σ (y i)) = σ a • fun i => σ (y i) from rfl, Matrix.mulVec_smul, dotProduct_smul,
      smul_eq_mul]
  conj_symm σ x y := by
    have hH := (stdGram_posDef h σ).isHermitian
    simp only [extForm, dotProduct, mulVec, map_sum, map_mul, Pi.star_apply, Complex.star_def, Complex.conj_conj,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have e := hH.apply i j
    simp only [Complex.star_def] at e
    rw [e]
    ring
  posDef σ n v hv := by
    rw [extForm_gram]
    refine (stdGram_posDef h σ).conjTranspose_mul_mul_same ?_
    rw [Matrix.mulVec_injective_iff]
    letI := σ.toAlgebra
    exact linearIndependent_algebraMap_comp_iff.2 hv
end GlobalTheory.HermExt


