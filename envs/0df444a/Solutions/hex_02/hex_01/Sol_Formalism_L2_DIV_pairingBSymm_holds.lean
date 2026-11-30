-- Prove2me | solution 1 for Formalism.L2.DIV.pairingBSymm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:52:23.496779+00:00
-- url     : https://prove2.me/submissions/b6d7d663-e4f8-49a5-80b0-77afec5ffa16

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Theorems.hex_53.hex_79.Thm_Formalism_L2_DIV_pairB_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution : PairBSymm := by
  intro K _ ι _ n lam F F'
  classical
  rw [pairB_apply, pairB_apply, fockB_eq_sum F F' (F.support ∪ F'.support) Finset.subset_union_left,
    fockB_eq_sum F' F (F.support ∪ F'.support) Finset.subset_union_right]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  ring
end Formalism.L2.DIV
