-- Prove2me | Definitions.hex_ad.hex_e2.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_YbOfEqOfCls
-- name    : Formalism_SharpRestriction_GrowthBounds_ChartComparison_YbOfEqOfCls
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:16:03.625834+00:00
-- url     : https://prove2.me/theorems/ade2a6c7-3401-53f5-964f-35015071cc7a
-- title:
--   Yb Of Eq Of Cls
-- statement:
--   Definitions and structural lemmas for Yb Of Eq Of Cls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/YbOfEqOfCls.lean

import Definitions.hex_f6.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_KerLabelsMu
import Definitions.hex_91.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_BadQNotOver
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.Forms NumberField IsDedekindDomain
variable {D : D7} {inQ : D.what₂.Tup → HeightOneSpectrum (𝓞 D.host.F) → Prop} (T : Formalism.L2.Herm.TwChTied D inQ)
  {Tw : TwForms D} {u : D.what₂.Word} {μ : D.what₂.Tup} {w : D.what₂.places.Pl}
  {h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}
def ClsCharted (K : KerLabelsMu Tw u μ w h Lv) (ch : ∀ j, Lv.comp j → T.Ch u μ j) : Prop :=
  ∀ j, j ≤ D.R.m → ∀ (a : Lv.comp j) (L : (Fl.Pj j).Tup), (Fl.Pj j).IsLatTup L → T.chOf u μ j (K.cls j a L) = ch j a
def ybOf (ch : ∀ j, Lv.comp j → T.Ch u μ j) (h1 : 1 ≤ D.R.m - 1) (a : Lv.comp (D.R.m - 1)) : T.Yb u μ h1 :=
  T.yb u μ h1 (ch (D.R.m - 1) a)
variable {T}
def chOfLoc {p : ℕ} {G : GAtP p} {j : ℕ} (Lp : LocPart D G (T.Ch u μ j) (D.R.N j)) (a : G.comp) : T.Ch u μ j := (Lp.eC.symm a).1
end Formalism.MainNotions.G.CmpJ
end


