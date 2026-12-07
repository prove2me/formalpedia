-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.gpt_ptOf_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:40:33.242605+00:00
-- url     : https://prove2.me/submissions/00c6dc2d-c72d-4848-a714-e62105d7aed9

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_c1.hex_d0.Thm_GlobalTheory_IntTerm_RecTerm_at_iff_isInCell
import Theorems.hex_5f.hex_4f.Thm_GlobalTheory_IntTerm_RecTerm_isInCell_ptOf
import Theorems.hex_84.hex_31.Thm_GlobalTheory_IntTerm_RecTerm_gpt_ptOf_ne_zero_iff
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
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG ZhatOM IsInCell ptMat)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS)
open GlobalTheory GlobalTheory.IntTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
open GlobalTheory.IntTerm.RecTerm
variable (t : RecTerm D u u')
namespace GlobalTheory.IntTerm.RecTerm
theorem _root_.solution (hG : t.GF D.host.F ≠ 0) (hR : t.relevant) :
    Formalism.MainNotions.S.LocalSplitGroups.Gpt (D.mem u).A.T (D.mem u').A.T t.ptOf ≠ 0 :=
  t.gpt_ptOf_ne_zero_iff.2 ⟨hG, (t.at_iff_isInCell _).2 (t.isInCell_ptOf hG hR)⟩
end GlobalTheory.IntTerm.RecTerm
