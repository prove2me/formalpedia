-- Prove2me | solution 1 for Formalism.L2.Pj.FundamentalDomainD5.t41a_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:06:42.331151+00:00
-- url     : https://prove2.me/submissions/0b8b6fd6-7e63-4cc6-b54d-b075182f6062

import Definitions.hex_07.hex_c9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_FundamentalDomainD5
import Definitions.hex_1b.hex_ba.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FrameAtMaximumOfTransference
import Definitions.hex_33.hex_df.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalShortVectorBoundOf
import Definitions.hex_05.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ShortVectorBound
import Definitions.hex_b6.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeBoundAtMaximumOfTransference
import Definitions.hex_f4.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainOfTransference
import Definitions.hex_5c.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxPointFrameOfTransference
import Definitions.hex_fc.hex_c9.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_D6P4Statement
import Theorems.hex_db.hex_8c.Thm_Formalism_L2_Pj_FundamentalDomainD5_d5_translation
import Theorems.hex_4e.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_latticeBoundAtMaximum_of_transference


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FundamentalDomainD5
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace Formalism.L2.Pj.FundamentalDomainD5
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.FD.LatticeBoundAtMaximum (E := E) :=
  ReciprocityTheory.ChartRestriction.G.FD.latticeBoundAtMaximum_of_transference d5_translation
end Formalism.L2.Pj.FundamentalDomainD5
