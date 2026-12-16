-- Prove2me | solution 1 for GlobalTheory.RowRep.locAt_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:28:49.253669+00:00
-- url     : https://prove2.me/submissions/a6595953-17d3-44a1-846c-9d79e296553b

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodular
import Definitions.hex_e6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealLineOfPeriodsOnLine
import Definitions.hex_e9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsFinOf
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_b5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodLocalGroupsNormalFramesSplitPlace
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_53.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RepresentationAtEveryPlace
import Theorems.hex_bd.hex_84.Thm_GlobalTheory_RowRep_jacGrp_mem_symR
import Theorems.hex_4a.hex_f0.Thm_GlobalTheory_RowRep_besGrp_mem_symR
import Theorems.hex_94.hex_5f.Thm_GlobalTheory_RowRep_frameScal_ne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ca.hex_4d.Thm_GlobalTheory_OddRank_row
import Theorems.hex_aa.hex_74.Thm_GlobalTheory_RowRep_idx_le
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {W : G.Weil} {U : Set T}
namespace GlobalTheory.RowRep
theorem _root_.solution (S : GridChoice W U) {t : T} (ht : t ∈ U) {w : Pl D.host.E} (hw : w ∈ locPl G t) {j : ℕ}
    (hi : j ∈ GlobalTheory.RowVal.idx D) (hj : j ≤ D.R.m) (hj' : j < (locGrid G t w).m) {r : GA D (G.V (.grid D.R.m j))}
    (hr : r ∈ GlobalTheory.RowVal.rowGrp G j) : locAt S.B t w j hj r ∈ rowR one_le_sLen hj' := by
  have hm := idx_le hi
  obtain ⟨n, hn⟩ := D.R.m_even
  have hF := S.row t ht w hw j hj'
  unfold GlobalTheory.RowVal.rowGrp at hr
  split_ifs at hr with h h'
  · exact jacGrp_mem_symR (G.rowDec j hj') _ (by omega) w _ _ _ hF (fun p => frameScal_ne w _ _ p) (topRank_eq G t w hj) (rank_vertex G t w (X := (D.R.m, j)) ⟨le_rfl, hj⟩) _ r hr
  · exact besGrp_mem_symR (G.rowDec j hj') _ _ _ w _ _ _ hF (fun p => frameScal_ne w _ _ p) (topRank_eq G t w hj) (rank_vertex G t w (X := (D.R.m, j)) ⟨le_rfl, hj⟩) _ r hr
  · omega
end GlobalTheory.RowRep
