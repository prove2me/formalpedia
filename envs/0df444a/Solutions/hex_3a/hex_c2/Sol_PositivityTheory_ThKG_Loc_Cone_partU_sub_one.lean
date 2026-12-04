-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.partU_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:58:24.388319+00:00
-- url     : https://prove2.me/submissions/8b1f3b56-7c5c-47cd-b118-4e558b3d225e

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_88.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqSumWeilComponentsAddTwoSmulLattice
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Theorems.hex_f4.hex_d0.Thm_PositivityTheory_ThKG_Loc_Cone_mat_partU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution {a : AF F} (ha : a * a = a) (g : UA σ J) : mat (partU ha g) - 1 = a • (mat g - 1) := by
  rw [mat_partU, smul_sub, sub_smul, one_smul]; abel
end PositivityTheory.ThKG.Loc.Cone
