-- Prove2me | solution 1 for Formalism.L2.Col.GFamS.Rat.posH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:44.041548+00:00
-- url     : https://prove2.me/submissions/7c4e79ce-6ab8-490f-8c6c-05746fdbc596

import Mathlib
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Definitions.hex_31.hex_37.Def_Formalism_LocalToGlobal_Columns_GFamS
import Definitions.hex_97.hex_da.Def_Formalism_LocalToGlobal_Columns_GFamSH
import Theorems.hex_f3.hex_52.Thm_Formalism_L2_Col_GFamS_Rat_toCSDOf
import Theorems.hex_a7.hex_33.Thm_Formalism_L2_Col_GFamS_posAt_ipAt
import Theorems.hex_a4.hex_72.Thm_Formalism_L2_Col_GFamS_gram_ipAt
import Theorems.hex_1e.hex_f1.Thm_Formalism_L2_Col_GSD_gram_ipAt
import Theorems.hex_ca.hex_55.Thm_Formalism_L2_Col_GSD_posAt_ipAt
import Theorems.hex_a6.hex_dc.Thm_Formalism_L2_Col_csd_hasRatBasis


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
open Formalism.L2.Col.GFamS
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFamS K)
variable {F}
variable (F)
variable {F}
variable (F)
variable {F}
namespace Formalism.L2.Col.GFamS
namespace Rat
theorem _root_.solution (R : F.Rat) (h : F.Ok) : F.PosH h := by
  intro v
  rw [← F.gram_ipAt h (csd_hasRatBasis _ (R.toCSDOf h F.outSec)) v]
  exact F.posAt_ipAt h R.pos (F.hB h) v
end Rat
end Formalism.L2.Col.GFamS
