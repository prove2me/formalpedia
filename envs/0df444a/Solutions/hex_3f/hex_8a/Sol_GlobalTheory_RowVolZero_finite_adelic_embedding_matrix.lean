-- Prove2me | solution 1 for GlobalTheory.RowVolZero.finite_adelic_embedding_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:13:31.987483+00:00
-- url     : https://prove2.me/submissions/e67139db-ed93-4417-aec4-d2cde0d377c4

import Mathlib
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthEmb
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_b9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittRankZeroEmbeddingMemLatticeCongruenceIff
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9f.hex_df.Thm_GlobalTheory_LatStab_finE_val
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_36.hex_c4.Thm_GlobalTheory_LevSplit_finE_val
import Theorems.hex_1e.hex_fe.Thm_GlobalTheory_LevSplit_finSw_incA
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_25.hex_8b.Thm_GlobalTheory_VecInv_finE_val
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf GlobalTheory.FunObj GlobalTheory.RowUnf GlobalTheory.RowChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowVolZero
variable {D : D7} {S S₀ : HSp D} (d : HypDec S S₀ 0)
namespace GlobalTheory.RowVolZero
theorem _root_.solution (g : GA D S₀) : (Lev.finE S (d.emb0 g)).1 =
    HMul.hMul (HMul.hMul (d.i₀.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) : Matrix (Fin S.rank) (Fin S₀.rank) (Lev.EAf D))
      (Lev.finE S₀ g).1 : Matrix (Fin S.rank) (Fin S₀.rank) (Lev.EAf D))
      (d.q0.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) : Matrix (Fin S₀.rank) (Fin S.rank) (Lev.EAf D)) := by
  have e1 : d.j0.map (GlobalTheory.LevSplit.finSw D) = d.i₀.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) := by
    ext i k; exact GlobalTheory.LevSplit.finSw_incA _
  have e2 : d.p0.map (GlobalTheory.LevSplit.finSw D) = d.q0.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) := by
    ext i k; exact GlobalTheory.LevSplit.finSw_incA _
  rw [GlobalTheory.LevSplit.finE_val, GlobalTheory.LevSplit.finE_val, GlobalTheory.FinPl.VLast.Transport.unitaryMatrix_rankZeroWittEmbedding_eq, Matrix.map_mul, Matrix.map_mul, e1, e2]
end GlobalTheory.RowVolZero
