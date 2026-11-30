-- Prove2me | solution 1 for Formalism.DivisionValues.lattice_gluing
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T14:26:19.227994+00:00
-- url     : https://prove2.me/submissions/28930aeb-97bf-4924-b32d-6be75e4db0c0

import Mathlib
import Definitions.hex_50.hex_64.Def_Formalism_QuotientMetricDivisors_LatticeGlueUnique
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_eb.hex_de.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionSecondStep
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Theorems.hex_71.hex_0e.Thm_Formalism_DivisionValues_GluingInclusion_glueLat_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.DivisionValues
open GluingInclusion Formalism.HermitianLatticesTheory
namespace Formalism.DivisionValues
theorem _root_.solution : LatticeGlue := by
  intro K _ _ D L0 L h0 hL hfin
  exact glueLat_spec L0 L h0 hL hfin
end Formalism.DivisionValues
