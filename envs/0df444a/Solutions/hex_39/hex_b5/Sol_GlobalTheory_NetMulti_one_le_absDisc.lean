-- Prove2me | solution 1 for GlobalTheory.NetMulti.one_le_absDisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:34.627148+00:00
-- url     : https://prove2.me/submissions/08c6112a-d7f9-4bf9-8761-9f46ac0cbb88

import Mathlib
import Definitions.hex_88.hex_fa.Def_Formalism_LocalToGlobal_ProjectiveLattices_JFDFree
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Definitions.hex_0e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NetSizeCubic
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetAllComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.PjFree
open GlobalTheory GlobalTheory.NetMulti
namespace GlobalTheory.NetMulti
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] : 1 ≤ dE E := by
  have h : (1 : ℤ) ≤ |discr E| := Int.one_le_abs (discr_ne_zero E)
  unfold dE
  exact_mod_cast h
end GlobalTheory.NetMulti
