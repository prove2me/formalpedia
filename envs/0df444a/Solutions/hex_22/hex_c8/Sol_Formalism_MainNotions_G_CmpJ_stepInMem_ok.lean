-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.stepInMem_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:15:37.594328+00:00
-- url     : https://prove2.me/submissions/a0a1bdb0-9276-413e-ad09-396574898d5a

import Definitions.hex_b5.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_OneChartLev
import Definitions.hex_91.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_BadQNotOver
import Definitions.hex_25.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_MemAll
import Theorems.hex_73.hex_4c.Thm_Formalism_MainNotions_G_CmpJ_stepInMem_top
import Theorems.hex_9a.hex_3d.Thm_Formalism_MainNotions_G_CmpJ_stepInMem_mid
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} {p : ℕ}
namespace Formalism.MainNotions.G.CmpJ
theorem _root_.solution (F : FormsTiedSym D u Ch chOf) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ D.R.m) (G : GAtP p) (X : MemStep F i h1 hi G)
    (w : D.what₂.places.Pl) : (stepInMem F i h1 hi G X).okW w := by
  by_cases h : i = D.R.m
  · rw [stepInMem_top F i h1 hi G X h]
    trivial
  · rw [stepInMem_mid F i h1 hi G X (by omega)]
    trivial
end Formalism.MainNotions.G.CmpJ
