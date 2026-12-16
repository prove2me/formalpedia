-- Prove2me | solution 1 for GlobalTheory.RowShape.lineId_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:24:52.521544+00:00
-- url     : https://prove2.me/submissions/4ce2b6da-6138-4172-ba55-46811134cd6a

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_62.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TiltSc
import Definitions.hex_a9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthDecSumLatticeSelfDual
import Definitions.hex_db.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthAtSumLatO
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_c0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsPeriodIdealLocalGeneratorAtSplitPoint
import Definitions.hex_b4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NegLineLatticeAndBesselCoreLatticeSelfDualSplit
import Theorems.hex_a1.hex_c9.Thm_GlobalTheory_RowShape_conjFI_AAbar
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_38.hex_d9.Thm_GlobalTheory_FinPl_LocGen_AA_ne_zero
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_1e.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistCoverDesign_AA_ne_zero
import Theorems.hex_31.hex_81.Thm_GlobalTheory_LatVacFull_AA_ne_zero
import Theorems.hex_1c.hex_86.Thm_GlobalTheory_SeeSaw_conjFI_AA
import Theorems.hex_97.hex_65.Thm_GlobalTheory_VacUnique_Den_AA_ne_zero
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal GlobalTheory.FinPl
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.RowShape
variable {D : D7}
namespace GlobalTheory.RowShape
theorem _root_.solution (D : D7) (j : ℕ) : lineId D j * GlobalTheory.SeeSaw.conjFI D (lineId D j) = 1 := by
  have hA := GlobalTheory.FinPl.LocGen.AA_ne_zero D
  have hB : D.host.AAbar ≠ 0 := by
    rw [← GlobalTheory.SeeSaw.conjFI_AA]; exact (map_ne_zero _).2 hA
  unfold lineId
  rw [map_mul, map_inv₀, map_pow, map_pow, GlobalTheory.SeeSaw.conjFI_AA, conjFI_AAbar]
  have hA' := pow_ne_zero ((D.R.m - 2 - j) / 2 + 1) hA
  have hB' := pow_ne_zero ((D.R.m - 2 - j) / 2 + 1) hB
  field_simp
end GlobalTheory.RowShape
