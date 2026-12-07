-- Prove2me | solution 2 for GlobalTheory.FlagNorm.mulVec_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:22:25.268819+00:00
-- url     : https://prove2.me/submissions/fc6df6aa-4d25-4c9b-8168-e7853d3c67ce

import Definitions.hex_c1.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecLineOneLeVecLine
import Definitions.hex_a6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix ComplexConjugate
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.StdPar GlobalTheory.EisUnfold
open GlobalTheory.Doubling (absE)
open GlobalTheory.EisMidHt (adVec)
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.FlagNorm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
omit [NumberField E]
theorem solution (g : GAd σ J) (y : Fin n → AF F ⊗[F] E) :
    (matHom _ σ J g).1 *ᵥ (matHom _ σ J g⁻¹).1 *ᵥ y = y := by 
  first | rfl | exact map_inv₀ _ _ | exact map_inv _ _ | exact map_div₀ _ _ _ | exact map_div _ _ _ | (ext; simp) | simp | simp_all | ring | omega
