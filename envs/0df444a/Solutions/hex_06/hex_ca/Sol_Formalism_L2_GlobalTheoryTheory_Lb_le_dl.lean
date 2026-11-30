-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Lb_le_dl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:22:57.141312+00:00
-- url     : https://prove2.me/submissions/a4c4d9d1-63ce-4557-a56b-b9bf30f87de3

import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_a0.hex_0e.Def_Formalism_LocalToGlobal_GlobalTheory_LevelZeroClassLatticeIntegral
import Theorems.hex_f7.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_Comp_mem_dl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory
open Formalism.UG Formalism.UG.CS Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Herm Formalism.L2.GlobalTheoryTheory.Comp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory
theorem _root_.solution {D : D7} (H : HermCols D) (u : D.what₂.Word) :
    (H.lev0 u).Lb ≤ dl D.sp.cm.sig (K0 D).J (H.lev0 u).Lb :=
  fun x hx => (mem_dl _ _ _ x).2 ((H.lev0 u).Lb_int x hx)
end Formalism.L2.GlobalTheoryTheory
