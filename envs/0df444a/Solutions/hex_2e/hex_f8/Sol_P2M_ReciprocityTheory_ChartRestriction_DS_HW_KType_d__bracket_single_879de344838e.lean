-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_d__bracket_single_879de344838e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:23.505802+00:00
-- url     : https://prove2.me/submissions/d077af69-bfcb-4bae-9098-1e595a2bb384

import Definitions.hex_19.hex_13.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OpEqExp
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_68.hex_3c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HasDerivAtRealOfComplex
import Theorems.hex_80.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_HW_KType_d__bracket_c1107c2409b2
import Theorems.hex_07.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_single_eq_kp
import Theorems.hex_ff.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_HW_inK_hermitian_unit
import Theorems.hex_e7.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_HW_inK_skew_hermitian_unit
import Theorems.hex_24.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_HW_brk_expand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HW
namespace KType
theorem _root_.solution {ε : Fin n → Bool} {Λ : Fin n → ℝ} (T : KType ε Λ)
    {a b c d : Fin n} (hab : ε a = ε b) (hcd : ε c = ε d) :
    T.dτ (Matrix.single a b 1) * T.dτ (Matrix.single c d 1) -
        T.dτ (Matrix.single c d 1) * T.dτ (Matrix.single a b 1) =
      T.dτ (Matrix.single a b 1 * Matrix.single c d 1 - Matrix.single c d 1 * Matrix.single a b 1) := by
  rw [single_eq_kp a b, single_eq_kp c d, brk_expand, map_add, map_add, map_smul, map_smul,
    brk_expand, map_add, map_add, map_add, map_smul, map_smul, map_smul,
    KType.dτ_bracket T (inK_hermitian_unit hab) (inK_hermitian_unit hcd), KType.dτ_bracket T (inK_hermitian_unit hab) (inK_skew_hermitian_unit hcd),
    KType.dτ_bracket T (inK_skew_hermitian_unit hab) (inK_hermitian_unit hcd), KType.dτ_bracket T (inK_skew_hermitian_unit hab) (inK_skew_hermitian_unit hcd)]
end KType
end ReciprocityTheory.ChartRestriction.DS.HW
