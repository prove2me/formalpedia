-- Prove2me | solution 1 for Formalism.L2.Col.r_eq_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:45:09.310793+00:00
-- url     : https://prove2.me/submissions/3bde43c8-3ca7-4cdf-9bea-f7c4c293402f

import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Theorems.hex_50.hex_ac.Thm_Formalism_BasicNotions_Ranks_rS_two
import Theorems.hex_a1.hex_94.Thm_Formalism_BasicNotions_Ranks_r_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn)
open Formalism.BasicNotions (Ranks)
namespace Formalism.L2.Col
theorem _root_.solution (R : Ranks) : R.r = R.k + 2 * R.rS + 1 := by
  have h1 := Ranks.r_eq (R := R)
  have h2 := Ranks.rS_two (R := R)
  omega
end Formalism.L2.Col
