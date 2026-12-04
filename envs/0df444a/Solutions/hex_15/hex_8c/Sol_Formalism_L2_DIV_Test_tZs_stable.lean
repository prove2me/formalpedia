-- Prove2me | solution 1 for Formalism.L2.DIV.Test.tZs_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:48:37.531216+00:00
-- url     : https://prove2.me/submissions/b8ce93d2-92e3-421e-bd00-7296f4b51b50

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_88.hex_18.Thm_Formalism_L2_DIV_BlockDat_goodF_stable
import Theorems.hex_d9.hex_3f.Thm_Formalism_L2_DIV_Test_tB_ok
import Theorems.hex_07.hex_12.Thm_Formalism_L2_DIV_Test_tX_irr
import Theorems.hex_73.hex_22.Thm_Formalism_L2_DIV_Test_tF_ok
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov
namespace Formalism.L2.DIV.Test
theorem _root_.solution : tZs.Stable := by
  have hs := tB.goodF_stable tF_ok.conj tB_ok tX_irr
  unfold DefSub.Stable
  refine ⟨fun t i => ?_, fun j t i => ?_⟩
  · rcases i with i | g
    · exact Submodule.map_le_iff_le_comap.mpr (hs.1 i)
    · exact Submodule.map_le_iff_le_comap.mpr (hs.2 g)
  · rcases i with i | g
    · exact Submodule.map_le_iff_le_comap.mpr (hs.1 i)
    · exact Submodule.map_le_iff_le_comap.mpr (hs.2 g)
end Formalism.L2.DIV.Test
