-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ThmBChain.rowBDataUnifR_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:53:40.940306+00:00
-- url     : https://prove2.me/submissions/2d425a37-4c08-4789-9051-e3fa11a5b429

import Mathlib
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
import Definitions.hex_15.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PointUniformity
import Definitions.hex_06.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_WeightedUniformRotatedOfExpansion
import Definitions.hex_39.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RMeasP
import Definitions.hex_ea.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ThmBChain
import Theorems.hex_e6.hex_be.Thm_Formalism_L2_SG_Pf_ThmBChain_rowBDataR_of_rest
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.L2.SG.LocWSOf
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Pf.BDat Formalism.L2.SG.Pf.BDatR Formalism.L2.SG.ThmBUseR
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ThmBChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.ThmBChain
theorem _root_.solution (h : RowRestUnifR) : RowBDataUnifR := by
  intro Cg cb Cw cT CT C0
  obtain ⟨C1, Cn, C'₀, Cl₀, hh⟩ := h Cg cb Cw cT CT C0
  refine ⟨C1, Cn, C'₀, Cl₀, ?_⟩
  intro C' Cl h1 h2 D large₂ X Y u u' hc hb X0 ψ ht sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hok ν hp
  exact rowBDataR_of_rest (hh C' Cl h1 h2 D large₂ X Y u u' hc hb X0 ψ ht sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hok ν hp)
end Formalism.L2.SG.Pf.ThmBChain
