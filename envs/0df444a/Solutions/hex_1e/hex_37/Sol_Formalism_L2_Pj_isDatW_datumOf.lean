-- Prove2me | solution 1 for Formalism.L2.Pj.isDatW_datumOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:15.757183+00:00
-- url     : https://prove2.me/submissions/4a9659c2-7fae-49f7-a751-e5c361f51fbb

import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Theorems.hex_25.hex_aa.Thm_Formalism_L2_Pj_epsW_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace Formalism.L2.Pj
theorem _root_.solution (D : D7) (hU) (j : ℕ) (hI : DatInt D j) (hL : DatLaws D j hI) :
    IsDatW D j (datumOf D (hU := hU) j hI hL) := by
  refine ⟨rfl, rfl, (latW D j).subtype, epsW D j, Submodule.injective_subtype _, Submodule.range_subtype _,
    fun x y => ?_⟩
  show ((sgnW D j * intForm (efQ D j) hI x y : ℤ) : ℚ) = _
  rw [Int.cast_mul, epsW_coe]
  congr 1
  exact intForm_cast (efQ D j) hI x y
end Formalism.L2.Pj
