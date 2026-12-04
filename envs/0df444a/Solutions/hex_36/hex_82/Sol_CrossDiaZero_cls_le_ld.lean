-- Prove2me | solution 1 for CrossDiaZero.cls_le_ld
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:38.944426+00:00
-- url     : https://prove2.me/submissions/ba35dde1-9404-45e1-b29f-e5c6627b0359

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_67.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Common
import Theorems.hex_3c.hex_2e.Thm_Formalism_L2_GlobalTheoryTheory_Comp_eq_glob_of_hat
import Theorems.hex_15.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_dual_class_lattice_eq_global
import Theorems.hex_42.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_tld_isLat
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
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
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix
variable {D : D7} {u : D.what₂.Word}
set_option synthInstance.maxHeartbeats 400000
namespace CrossDiaZero
theorem _root_.solution (T : Forms0 D u) (c : (D.mem u).C.cls 0) :
    clsCrd D u 0 (Nat.zero_le _) c ≤ Ld D u 0 (Nat.zero_le _) c := by
  have h1 : clsCrd D u 0 (Nat.zero_le _) c = Formalism.UG.CS.globLat (T.cls0.y c).1 T.cls0.lev.Lb :=
    Formalism.L2.GlobalTheoryTheory.Comp.eq_glob_of_hat (tld_isLat (D := D) (u := u) 0 (Nat.zero_le _) c) _
      (fun x => T.cls0.y_lat c x)
  rw [h1, dual_class_lattice_eq_global T.cls0 c]
  intro x hx
  have hLb : T.cls0.lev.Lb ≤ Formalism.L2.GlobalTheoryTheory.Comp.dl (sigD D) (gramN D 0 (Nat.zero_le _)) T.cls0.lev.Lb :=
    fun y hy => Submodule.subset_span (T.cls0.lev.Lb_int y hy)
  exact Submodule.span_mono (Set.image_mono hLb) hx
end CrossDiaZero
