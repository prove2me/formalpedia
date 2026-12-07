-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SD_k.inFrame_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T03:54:43.573314+00:00
-- url     : https://prove2.me/submissions/547ffe73-a24f-4d80-824e-d2c675cde9c8

import Definitions.hex_b2.hex_7d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_MatrixRepMul
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_8b.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopRelA
import Theorems.hex_da.hex_58.Thm_PositivityTheory_SiegelWeilFormula_SD_inFrame_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.SD
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
theorem solution (x y : d.G) : inFrame d.b (x * y) = inFrame d.b x * inFrame d.b y := by 
  simp only [inFrame, incM, mat2]
  have hcancel : d.b.1.map (inclR (F := F) (AF F)) * (d.b⁻¹).1.map (inclR (F := F) (AF F)) = 1 := by
    rw [← Matrix.map_mul]
    have hmul : d.b.1 * (d.b⁻¹).1 = 1 := Units.mul_inv d.b
    rw [hmul]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hxy : (x * y : d.G).1.1 = x.1.1 * y.1.1 := rfl
  rw [hxy]
  simp only [mul_assoc]
  rw [← mul_assoc (d.b.1.map (inclR (F := F) (AF F))), hcancel, one_mul]
