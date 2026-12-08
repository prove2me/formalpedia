-- Prove2me | solution 1 for Formalism.L2.Col.ColIface.du_le_dM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T05:42:37.442692+00:00
-- url     : https://prove2.me/submissions/9528ff6e-73a6-4e58-b280-5f3aad732e4f

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
import Theorems.hex_15.hex_4c.Thm_Formalism_L2_Col_Fields_Ok_f_pos
import Theorems.hex_32.hex_ec.Thm_Formalism_L2_Col_Sizes_T_big


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
open Formalism.L2.Col.ColIface
variable {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} (C : ColIface K I)
namespace Formalism.L2.Col.ColIface
theorem _root_.solution (u : I) : C.du u ≤ C.dM u := by
  have h1 := C.rank_ram u
  have hT : (4 : ℝ) ≤ (C.T u : ℝ) := by
    have h2 := C.T_big u
    have h3 := C.f_pos
    exact_mod_cast (show 4 ≤ C.T u by omega)
  have h4 : (0 : ℝ) ≤ 1 - 1 / ((C.T u : ℝ) - 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have h5 : 1 - 1 / ((C.T u : ℝ) - 1) ≤ 1 := by
    have : (0 : ℝ) ≤ 1 / ((C.T u : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
    linarith
  have h6 : (1 - 1 / ((C.T u : ℝ) - 1)) ^ C.f ≤ 1 := pow_le_one₀ h4 h5
  have h7 : (Fintype.card (C.M u).ι : ℝ) ≤ (Fintype.card (C.Mf u).ι : ℝ) := by
    rw [h1]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h6
  exact_mod_cast h7
end Formalism.L2.Col.ColIface
