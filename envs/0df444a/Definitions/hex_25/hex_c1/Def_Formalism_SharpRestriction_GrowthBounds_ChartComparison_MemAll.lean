-- Prove2me | Definitions.hex_25.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_MemAll
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_MemAll
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:30:22.097725+00:00
-- url     : https://prove2.me/theorems/25c15dc2-d895-5826-9c59-ff0d64e42930
-- title:
--   Mem All
-- statement:
--   Definitions and structural lemmas for Mem All, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/MemAll.lean

import Definitions.hex_b5.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_OneChartLev
import Definitions.hex_91.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_BadQNotOver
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
namespace Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {Ch : ℕ → Type} {chOf : ∀ i, (D.mem u).C.cls i → Ch i} {p : ℕ}
structure MemStep (F : FormsTiedSym D u Ch chOf) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ D.R.m) (G : GAtP p) where

  dtTop : ∀ h : i = D.R.m, DetTie (F.cls i hi (Or.inr h)).lev
  locTop : i = D.R.m → LocPart D G Unit (D.R.N i)

  dtMid : ∀ (h2 : i + 1 ≤ D.R.m) (β : Ch i), DetTie (F.ch i h1 h2 β).lev
  locMid : i + 1 ≤ D.R.m → LocPart D G (Ch i) (D.R.N i)
open Classical in

def stepInMem (F : FormsTiedSym D u Ch chOf) (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ D.R.m) (G : GAtP p) (X : MemStep F i h1 hi G) :
    StepIn (D.fm u) i hi G :=
  if h : i = D.R.m then
    stepInOne (F.val i hi (Or.inr h)) G (X.dtTop h) (X.locTop h).cmpt (X.locTop h).eC (X.locTop h).loc (X.locTop h).pos
  else
    stepInMid F i h1 (by omega) G (X.dtMid (by omega)) (X.locMid (by omega)).cmpt (X.locMid (by omega)).eC
      (X.locMid (by omega)).loc (X.locMid (by omega)).pos
end Formalism.MainNotions.G.CmpJ
end


