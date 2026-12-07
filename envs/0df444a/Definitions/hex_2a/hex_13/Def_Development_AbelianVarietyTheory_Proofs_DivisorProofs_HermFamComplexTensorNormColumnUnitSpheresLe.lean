-- Prove2me | Definitions.hex_2a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamComplexTensorNormColumnUnitSpheresLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermFamComplexTensorNormColumnUnitSpheresLe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T18:56:06.54321+00:00
-- url     : https://prove2.me/theorems/2a13b156-a766-51f4-9ae1-2706af0fbae9
-- title:
--   Herm Fam Complex Tensor Norm Column Unit Spheres Le
-- statement:
--   Definitions and structural lemmas for Herm Fam Complex Tensor Norm Column Unit Spheres Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermFamComplexTensorNormColumnUnitSpheresLe.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_30.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductOfVectorMultiplicationsMemFiltrationLattiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HSShort.ColNorm
variable {F A : Type} [Field F] [NumberField F] [AddCommGroup A] [Module F A] [Module (𝓞 F) A]
  [IsScalarTower (𝓞 F) F A]
end GlobalTheory.HSShort.ColNorm


