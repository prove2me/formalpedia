-- Prove2me | solution 1 for Formalism.L2.Col.GFam.PosH.frameOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:55:57.695782+00:00
-- url     : https://prove2.me/submissions/d17de10d-92b5-4b14-9580-2ac85236e38c

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Theorems.hex_0b.hex_34.Thm_Formalism_L2_DIV_frameOfSpec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)
variable {F}
namespace Formalism.L2.Col.GFam
namespace PosH
theorem _root_.solution {h : F.Ok} (hp : F.PosH h) (L : Submodule (𝓞 K) F.Forms) : FrameOK (F.toH h L) :=
  fun v => (frameOfSpec _ _ (hp v)).1
end PosH
end Formalism.L2.Col.GFam
