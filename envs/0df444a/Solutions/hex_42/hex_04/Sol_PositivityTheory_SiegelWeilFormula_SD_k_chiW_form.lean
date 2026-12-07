-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SD_k.chiW_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:33:23.893375+00:00
-- url     : https://prove2.me/submissions/5d45592f-b64d-49a1-9b01-7257304f7aac

import Definitions.hex_6a.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalWeilOperators_LocOpMMLaw
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_ce.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopChiW
import Definitions.hex_48.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopChiWPf
import Definitions.hex_64.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopCore
import Definitions.hex_7e.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopStepMVal
import Definitions.hex_50.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopAway
import Definitions.hex_a4.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopLocForm
import Definitions.hex_a1.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopMChar
import Theorems.hex_1e.hex_75.Thm_PositivityTheory_SiegelWeilFormula_SD_k_chiW_mul
import Theorems.hex_fe.hex_39.Thm_PositivityTheory_SiegelWeilFormula_SD_k_chiW_cont
import Theorems.hex_bf.hex_79.Thm_PositivityTheory_SiegelWeilFormula_SD_k_chiW_norm
import Theorems.hex_12.hex_ef.Thm_PositivityTheory_SiegelWeilFormula_SD_k_chiW_pos
import Theorems.hex_43.hex_f7.Thm_GlobalTheory_T_continuous_unitary_multiplicative_eq_arg_pow
import Theorems.hex_36.hex_20.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_cont
import Theorems.hex_ff.hex_e5.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_mul
import Theorems.hex_ce.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_norm
import Theorems.hex_e5.hex_77.Thm_PositivityTheory_SiegelWeilFormula_SD_chiW_pos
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
open PositivityTheory PositivityTheory.SiegelWeilFormula
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.SD
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
namespace PositivityTheory.SiegelWeilFormula.SD
namespace _root_.PositivityTheory.SiegelWeilFormula.SD_k
theorem _root_.solution (w : InfinitePlace F) : ∃ k : ℤ, ∀ z : ℂ, z ≠ 0 → d.chiW w z = (z / (‖z‖ : ℂ)) ^ k :=
  GlobalTheory.T.continuous_unitary_multiplicative_eq_arg_pow (d.chiW w) (d.chiW_mul w) (d.chiW_cont w) (d.chiW_norm w) (d.chiW_pos w)
end _root_.PositivityTheory.SiegelWeilFormula.SD_k
end PositivityTheory.SiegelWeilFormula.SD
