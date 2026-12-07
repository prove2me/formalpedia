-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.form_w_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:26:18.031248+00:00
-- url     : https://prove2.me/submissions/e12839ec-5331-4b1c-97f8-c2ae68af93c5

import Definitions.hex_f5.hex_d8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SingularHermitian_MatrixEqFrameConjugate
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_01.hex_3c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKrdPlace
import Definitions.hex_e4.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKsingGrp
import Theorems.hex_be.hex_35.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_mul_k
import Theorems.hex_7a.hex_cd.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_transpose_k
import Theorems.hex_56.hex_29.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_frame_adelic_k
import Theorems.hex_f2.hex_d9.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_form_adelic_k
import Theorems.hex_13.hex_e2.Thm_PositivityTheory_SiegelWeilFormula_KSing_UnitaryGroupBasics_cw_Q_k
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_14.hex_a3.Thm_PositivityTheory_SiegelWeilFormula_Place_cw_cA_k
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KSing
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
variable {n : ℕ}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
theorem _root_.solution (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ) (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d) (w : InfinitePlace F) (x : d.G) :
    (d.cw w (inFrame d.b x))ᵀ * Krd.Qc d.n R.ε * (d.cw w (inFrame d.b x)).map star = Krd.Qc d.n R.ε := by
  have h := congrArg (d.cw w) (_root_.PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.form_adelic_k d x)
  rw [_root_.PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.frame_adelic_k d R, _root_.PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.cw_mul_k, _root_.PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.cw_mul_k, _root_.PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.cw_Q_k, _root_.PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics.cw_transpose_k, _root_.PositivityTheory.SiegelWeilFormula.Place.cw_cA_k] at h
  exact h
end PositivityTheory.SiegelWeilFormula.KSing.UnitaryGroupBasics
