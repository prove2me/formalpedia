-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.intAtJ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:07:38.951368+00:00
-- url     : https://prove2.me/submissions/22398b80-f324-4077-bb03-ca35e95d3fb7

import Definitions.hex_f2.hex_e8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_CmpGlMemMIff
import Definitions.hex_af.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_NrmAMemAdForms
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_aa.hex_db.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_BlockRationalityField
import Definitions.hex_bb.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecAct
import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  (M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P) {p : ℕ}
attribute [instance] StepIn.fin
open Formalism.MainNotions.G.CmpJ.StepIn
variable {M} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
variable {S}
variable (S)
namespace Formalism.MainNotions.G.CmpJ.StepIn
theorem _root_.solution (w : D.what₂.places.Pl) (hw : S.okW w) (x : (M.lat i).V) :
    (∀ β cl, S.IntAtJ w β x cl) ↔ x ∈ locW D.what₂.places w (M.lat i).L := by
  have h := S.val.lat w hw x
  constructor
  · intro h1
    exact h.2 fun c B hB => h1 (S.chOf c) ⟨c, rfl⟩ B hB
  · intro h1 β cl B hB
    exact h.1 h1 cl.1 B hB
end Formalism.MainNotions.G.CmpJ.StepIn
