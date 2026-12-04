-- Prove2me | Definitions.hex_c1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpJMemSpan
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:17:45.455823+00:00
-- url     : https://prove2.me/theorems/c16e087c-7279-5a87-83a3-2c9b8e45bafb
-- title:
--   Cmp JMem Span
-- statement:
--   Definitions and structural lemmas for Cmp JMem Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/CmpJMemSpan.lean

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_06.hex_5a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieWeak
import Definitions.hex_8a.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TieDim
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} {S : StepIn M i hi G}
namespace StepIn
def IwF (S : StepIn M i hi G) (β : S.Ch) : Prop :=
  ∀ v (a : D.host.F), (S.loc β).iw v (algebraMap D.host.F D.host.E a) =
    ((S.loc β).eQ v).symm (algebraMap D.host.F (((S.loc β).pl v).1.adicCompletion D.host.F) a)
end StepIn
end Formalism.MainNotions.G.CmpJ
end


