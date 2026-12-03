-- Prove2me | solution 1 for Formalism.L2.G.Cmp.span_M_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:12:09.39418+00:00
-- url     : https://prove2.me/submissions/16cf3d3e-b8cf-462a-96e1-98aec893c373

import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_0f.hex_ae.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_YvRatOfValRat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions
variable {D : D7} (c : LatCmp D)
namespace Formalism.L2.G.Cmp
theorem _root_.solution u (w : D.what₂.places.Pl) (hg : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) :
    Submodule.span (D.gat u w hg).Kf ((D.gat u w hg).M : Set (D.gat u w hg).Fn) ≤
      Submodule.span (D.gat u w hg).Kf (Set.range (c.cmp u w hg)) := by
  rw [Submodule.span_le]
  intro F hF
  rw [← c.cmp_M u w hg] at hF
  exact Submodule.span_le_restrictScalars (D.gat u w hg).O (D.gat u w hg).Kf _
    (Submodule.span_mono (Set.image_subset_range _ _) hF)
end Formalism.L2.G.Cmp
