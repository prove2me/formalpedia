-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Tpar.frame_xy_A
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:51.825479+00:00
-- url     : https://prove2.me/submissions/2455c101-cff4-4a10-84ec-075886e6dd5c

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_b4.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SiegelWeilAnisoOf
import Definitions.hex_c5.hex_57.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SecLaw
import Definitions.hex_46.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaParabolic_InvMulSelfMatrixDoubled
import Theorems.hex_80.hex_22.Thm_PositivityTheory_SiegelWeilFormula_Tpar_incM_mul
import Theorems.hex_b0.hex_0d.Thm_PositivityTheory_SiegelWeilFormula_Tpar_incM_transpose
import Theorems.hex_ff.hex_76.Thm_PositivityTheory_SiegelWeilFormula_Tpar_incM_one
import Theorems.hex_d8.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_Tpar_incM_map_cA
import Theorems.hex_a0.hex_37.Thm_PositivityTheory_SiegelWeilFormula_Tpar_dbl_incM
import Theorems.hex_70.hex_73.Thm_PositivityTheory_SiegelWeilFormula_Tpar_frame_xy
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tpar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.Tpar
theorem _root_.solution {b : GL (Fin n ⊕ Fin n) E} (h : IsFrame2 σ Y b) :
    (incM F b.1.toCols₁)ᵀ * dbl (incM F Y.J) * (incM F b.1.toCols₂).map (cA σ) = 1 := by
  rw [incM_map_cA, dbl_incM, ← incM_transpose, ← incM_mul, ← incM_mul, frame_xy h, incM_one]
end PositivityTheory.SiegelWeilFormula.Tpar
