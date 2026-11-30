-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QLScale.glint_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:03:18.49529+00:00
-- url     : https://prove2.me/submissions/9f8a7e44-3d5c-4d67-b9a2-e6088c7dfea7

import Mathlib
import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_35.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CartanDecompositionGeneralLinearStatement
import Definitions.hex_e6.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MemIntegralGLIffIntegralUnitDetStatement
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_4a.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixHaarRightTranslate
import Theorems.hex_6c.hex_3f.Thm_GlobalTheory_CompanionTheory_QLScale_intMat_mul
import Theorems.hex_af.hex_5d.Thm_GlobalTheory_CompanionTheory_QLScale_map_eq_smul
import Theorems.hex_73.hex_32.Thm_GlobalTheory_CompanionTheory_QLScale_mem_stab
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_T_mem_integralGL_iff_integral_unit_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QLScale
open scoped ENNReal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.QLScale
theorem _root_.solution (hLF : LF O ϖ nrm q) {n m : ℕ} [BorelSpace (Matrix (Fin n) (Fin m) F)]
    {dx : Measure (Matrix (Fin n) (Fin m) F)}
    (hinv : dx.IsAddLeftInvariant) (h1 : dx (intMat O n m) = 1) {k : GL (Fin m) F}
    (hk : k ∈ GLint O m) : k ∈ stab nrm dx := by
  have hk' : IsInt O (k : Matrix (Fin m) (Fin m) F) ∧
      IsInt O ((k⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) := hk
  have hdet : nrm (k : Matrix (Fin m) (Fin m) F).det = 1 := ((GlobalTheory.T.mem_integralGL_iff_integral_unit_det hLF m k).1 hk).2
  rw [mem_stab, map_eq_smul hLF hinv h1 (rightMul n k)]
  have hpre : (rightMul n k : Matrix (Fin n) (Fin m) F → _) ⁻¹' intMat O n m = intMat O n m := by
    ext x
    change x * (k : Matrix (Fin m) (Fin m) F) ∈ intMat O n m ↔ x ∈ intMat O n m
    constructor
    · intro hx
      have h2 := intMat_mul hx hk'.2
      rwa [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one] at h2
    · intro hx
      exact intMat_mul hx hk'.1
  rw [hpre, h1, scale, hdet, inv_one, one_pow, ENNReal.ofReal_one]
end GlobalTheory.CompanionTheory.QLScale
