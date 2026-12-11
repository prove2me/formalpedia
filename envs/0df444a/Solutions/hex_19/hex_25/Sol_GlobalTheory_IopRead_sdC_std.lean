-- Prove2me | solution 1 for GlobalTheory.IopRead.sdC_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T20:58:38.919864+00:00
-- url     : https://prove2.me/submissions/3b37fc9e-0170-41e1-ab5e-cad9f3fc34ee

import Mathlib
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCOfSd
import Definitions.hex_83.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealIndicatorReadsNormPowMulIntertwinedVacuum
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_CompletedLattice_moves_one
import Theorems.hex_f4.hex_a7.Thm_GlobalTheory_FinWeil_IopSum_sd_of_moves
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_InertSign_moves_one
import Theorems.hex_7f.hex_da.Thm_GlobalTheory_InertSign_sd_of_moves
import Theorems.hex_0f.hex_f3.Thm_GlobalTheory_IopRead_isSelfDualC_of_sd
import Theorems.hex_f1.hex_87.Thm_GlobalTheory_NormSum_VacMove_moves_one
import Theorems.hex_f7.hex_73.Thm_GlobalTheory_NormSum_VacMove_sd_of_moves
import Theorems.hex_d5.hex_17.Thm_GlobalTheory_RatEqui_Col_moves_one
import Theorems.hex_fa.hex_b4.Thm_GlobalTheory_RatEqui_Col_sd_of_moves
import Theorems.hex_93.hex_bf.Thm_GlobalTheory_RatEqui_moves_one
import Theorems.hex_92.hex_ee.Thm_GlobalTheory_RatRow_moves_one
import Theorems.hex_31.hex_13.Thm_GlobalTheory_RatRow_sd_of_moves
import Theorems.hex_f9.hex_20.Thm_GlobalTheory_SW_Base_moves_one
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_ThetaStab_moves_one
import Theorems.hex_cb.hex_d0.Thm_GlobalTheory_VacuumScalar_moves_one
import Theorems.hex_c1.hex_c7.Thm_GlobalTheory_VacuumScalar_sd_of_moves
import Theorems.hex_63.hex_25.Thm_GlobalTheory_WeilInter_sd_of_moves
import Theorems.hex_91.hex_21.Thm_GlobalTheory_WeilTheta_sd_of_moves
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LatVac
open Formalism.L2.DIV (starO starO_coe)
open Formalism.MainNotions.TaylorLogMetric (Hf qH U)
open Formalism.MainNotions.StandardLatticesGL3 (wdPh ee KLat)
open GlobalTheory.SkewIndex (skewEnt)
open GlobalTheory.IndefiniteRowSideFullHecke.PolarLatticePairs (matIn)
open GlobalTheory.ThetaLatticePoints (ptHom)
noncomputable section
open GlobalTheory GlobalTheory.IopRead
variable {D : D7}
variable {S T : HSp D} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {δ : ℂ}
namespace GlobalTheory.IopRead
theorem _root_.solution {V : HSp D} (hV : V.gram = 1) : IsSelfDualC V (stdL D V.rank) :=
  isSelfDualC_of_sd hV (GlobalTheory.NormSum.VacMove.sd_of_moves (GlobalTheory.NormSum.VacMove.moves_one D _))
end GlobalTheory.IopRead
