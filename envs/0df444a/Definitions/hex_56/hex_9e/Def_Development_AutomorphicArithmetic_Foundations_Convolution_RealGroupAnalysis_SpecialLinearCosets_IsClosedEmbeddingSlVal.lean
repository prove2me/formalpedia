-- Prove2me | Definitions.hex_56.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_IsClosedEmbeddingSlVal
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_IsClosedEmbeddingSlVal
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T01:05:02.309145+00:00
-- url     : https://prove2.me/theorems/569eaaaa-f050-5397-9ea5-d88edc1633b3
-- title:
--   Is Closed Embedding Sl Val
-- statement:
--   Definitions and structural lemmas for Is Closed Embedding Sl Val, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/SpecialLinearCosets/IsClosedEmbeddingSlVal.lean

import Definitions.hex_e7.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_GoodU
import Definitions.hex_47.hex_af.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_ClosedEmbeddingVal
import Definitions.hex_11.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_IndicatorMemSB
import Definitions.hex_d7.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_SpecialLinearCosets_DetMulInv
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.H UpperTheory.ConvolutionTheory.R2.I
open scoped Classical
theorem isClosedEmbedding_slVal {F : Type} [Field F] [NumberField F] (v : P F) :
    IsClosedEmbedding (fun m : SL v => (m.1 : M2 v)) := by
  have hc : IsClosed {A : M2 v | A.det = 1} :=
    isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
  exact hc.isClosedEmbedding_subtypeVal
noncomputable def resL {F : Type} [Field F] [NumberField F] (v : P F) :
    SB (M2 v) →ₗ[ℂ] SB (SL v) where
  toFun b := ⟨fun m => b.1 m.1,
    b.2.1.comp_continuous (isClosedEmbedding_slVal v).continuous,
    b.2.2.comp_isClosedEmbedding (isClosedEmbedding_slVal v)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def trM {F : Type} [Field F] [NumberField F] {v : P F} (g : SL v)
    (b : SB (M2 v)) : SB (M2 v) :=
  let e : M2 v ≃ₜ M2 v :=
    { toFun := fun m => m * g.1
      invFun := fun m => m * (g⁻¹ : SL v).1
      left_inv := fun m => by
        show m * g.1 * (g⁻¹ : SL v).1 = m
        rw [mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, mul_one]
      right_inv := fun m => by
        show m * (g⁻¹ : SL v).1 * g.1 = m
        rw [mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one, mul_one]
      continuous_toFun := continuous_id.matrix_mul continuous_const
      continuous_invFun := continuous_id.matrix_mul continuous_const }
  ⟨fun m => b.1 (e m), b.2.1.comp_continuous e.continuous, b.2.2.comp_homeomorph e⟩


