-- Prove2me | Definitions.hex_bf.hex_5f.Def_CVQC_CCZ_8f6f81e274
-- name    : CVQC_CCZ_8f6f81e274
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T14:21:28.765976+00:00
-- url     : https://prove2.me/theorems/bf5feb48-aa55-541d-a3ef-0c4f9b5d460a
-- title:
--   CCZ Native Original Decoder Phase Mass
-- statement:
--   - **CCZ Native Original Decoder Phase Mass.** The original decoded phase register has unit norm on its physical support, preserving the squared norm of any untouched amplitude.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderPhaseMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPhaseMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderPhaseMass.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6



set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms PauliBinary
open scoped Classical

private abbrev PhaseBits := Fin 3 → Fin 5 → ZMod 2
private abbrev FixedBits := Fin 3 → ZeroAncilla

private def decoderPhaseBasis : Qubits 42 ≃ PhaseBits × FixedBits :=
  let B := ((bitsEquiv 42).symm.trans
    (Equiv.arrowCongr (finProdFinEquiv : Fin 3 × Fin 14 ≃ Fin 42).symm (Equiv.refl (ZMod 2)))).trans
      (Equiv.curry _ _ _)
  let S := (Equiv.arrowCongr (finSumFinEquiv : Fin 5 ⊕ Fin 9 ≃ Fin 14).symm (Equiv.refl (ZMod 2))).trans
    (Equiv.sumArrowEquivProdArrow (Fin 5) (Fin 9) (ZMod 2))
  B.trans ((Equiv.piCongrRight (fun _ : Fin 3 => S)).trans (Equiv.arrowProdEquivProdArrow _ _ _))

private theorem decoderPhaseBasis_zeros (a : Qubits 42) :
    decoderZZeros a ↔ (decoderPhaseBasis a).2 = 0 := by
  let z (r : Fin 3) := (decoderPhaseBasis a).2 r
  change (z 0,z 1,z 2) = (0,0,0) ↔ z = 0
  constructor
  · intro h
    funext r
    fin_cases r
    · exact congrArg Prod.fst h
    · exact congrArg (fun x : Blocks ZeroAncilla => x.2.1) h
    · exact congrArg (fun x : Blocks ZeroAncilla => x.2.2) h
  · intro h
    rw [h]
    rfl

private theorem phaseResourceColumn_norm (b : Qubits 3) :
    ‖(phaseResourceColumn b : ℂ)‖ = (Real.sqrt 2)⁻¹ ^ 3 := by
  have hPos : 0 ≤ (Real.sqrt 2)⁻¹ ^ 3 := by positivity
  change ‖((if b 0 && b 1 && b 2 then -((Real.sqrt 2)⁻¹ ^ 3) else (Real.sqrt 2)⁻¹ ^ 3 : ℝ) : ℂ)‖ = _
  split <;> simp only [Complex.ofReal_neg,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hPos]

private theorem phaseResourceColumn_abs (b : Qubits 3) :
    |phaseResourceColumn b| = (Real.sqrt 2)⁻¹ ^ 3 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using phaseResourceColumn_norm b

private theorem inverseSqrt_even (x : ℝ) (h : 0 ≤ x) (k : ℕ) :
    (Real.sqrt x)⁻¹ ^ (2*k) = x⁻¹ ^ k := by
  rw [pow_mul,inv_pow,Real.sq_sqrt h]

private theorem decodedPhaseInput_normSq {R : Type*} (η : R → ℂ) (a : Qubits 42) (r : R) :
    ‖decodedPhaseInput η a r‖ ^ 2 =
      if decoderZZeros a then (2 : ℝ)⁻¹ ^ 15 * ‖η r‖ ^ 2 else 0 := by
  change ‖(((Real.sqrt 8)⁻¹ : ℝ) : ℂ) ^ 3 * (if decoderZZeros a then
    (phaseResourceColumn (nativeLogicalColumn 0 a) : ℂ) *
      (phaseResourceColumn (nativeLogicalColumn 1 a) : ℂ) * η r else 0)‖ ^ 2 = _
  by_cases h : decoderZZeros a
  · have hPos : 0 ≤ (Real.sqrt 8)⁻¹ := by positivity
    simp only [if_pos h,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hPos,
      phaseResourceColumn_abs,mul_pow,← pow_mul]
    rw [show 3*2 = 2*3 by decide, inverseSqrt_even 8 (by norm_num) 3,
      inverseSqrt_even 2 (by norm_num) 3]
    ring
  · simp only [if_neg h,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- The original decoded phase register has unit norm on its physical
support, preserving the squared norm of any untouched amplitude. -/
theorem decodedPhaseInput_weight {R : Type*} (η : R → ℂ) (r : R) :
    (∑ a : Qubits 42, ‖decodedPhaseInput η a r‖ ^ 2) = ‖η r‖ ^ 2 := by
  let E := decoderPhaseBasis
  let f (a : PhaseBits × FixedBits) : ℝ := if a.2 = 0 then (2 : ℝ)⁻¹ ^ 15 * ‖η r‖ ^ 2 else 0
  have h (a : Qubits 42) : ‖decodedPhaseInput η a r‖ ^ 2 = f (E a) := by
    rw [decodedPhaseInput_normSq]
    change (if decoderZZeros a then _ else 0) =
      if (decoderPhaseBasis a).2 = 0 then _ else 0
    by_cases hZ : (decoderPhaseBasis a).2 = 0
    · rw [if_pos ((decoderPhaseBasis_zeros a).mpr hZ),if_pos hZ]
    · rw [if_neg (fun h => hZ ((decoderPhaseBasis_zeros a).mp h)),if_neg hZ]
  calc
    _ = ∑ a : Qubits 42, f (E a) := Finset.sum_congr rfl (fun a _ => h a)
    _ = ∑ a : PhaseBits × FixedBits, f a := E.sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [f,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hCard : Fintype.card PhaseBits = 2^15 := by norm_num [PhaseBits,Fintype.card_pi,ZMod.card]
      rw [hCard]
      norm_num
      ring

end QSampVerif.TriorthogonalCCZ


