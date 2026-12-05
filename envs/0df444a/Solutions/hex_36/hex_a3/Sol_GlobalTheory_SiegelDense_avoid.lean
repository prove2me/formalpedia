-- Prove2me | solution 1 for GlobalTheory.SiegelDense.avoid
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:03:30.320382+00:00
-- url     : https://prove2.me/submissions/915740e2-4c4d-4f30-92fb-7c0bb207b3fb

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Definitions.hex_95.hex_d6.Def_Development_AbelianVarietyTheory_Counterexamples_AdelicSplittingExamples_LfacDenominatorNeZero
import Definitions.hex_f7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentCutoffTendstoAdelicUnitaryStatement
import Definitions.hex_83.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelUnipotentAntidiagonalCornerStatement
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointPolynomialIdempotentUnitValueStatement
import Definitions.hex_0c.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCornerUnitOfRightInverseStatement
import Definitions.hex_b7.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjSkewDetUnitOfAvoidanceStatement
import Definitions.hex_0b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseInvertibleAntidiagonalCornerDoubledUnitary
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_T_exists_rationalPoint_polynomial_idempotentUnit_value

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.SiegelDense
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (S : Finset (HeightOneSpectrum (𝓞 F))) (ψ : Polynomial (AE F E)),
    (∀ (Ω : Type) [Field Ω] (φ : AE F E →+* Ω),
      φ (algebraMap (AF F) (AE F E) (GlobalTheory.LocalGlobalChar.eps S)) = 1 → ψ.map φ ≠ 0) →
    ∃ t : F, IsUnit (algebraMap (AF F) (AE F E) (GlobalTheory.LocalGlobalChar.eps S) * ψ.eval (algebraMap F (AE F E) t) +
      (1 - algebraMap (AF F) (AE F E) (GlobalTheory.LocalGlobalChar.eps S))) := by
  exact GlobalTheory.T.exists_rationalPoint_polynomial_idempotentUnit_value
