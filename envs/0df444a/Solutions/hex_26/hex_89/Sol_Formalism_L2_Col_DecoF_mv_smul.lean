-- Prove2me | solution 1 for Formalism.L2.Col.DecoF.mv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:57:50.48028+00:00
-- url     : https://prove2.me/submissions/dd9b07ce-a557-4bfb-8e76-26f901446c96

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_e6.hex_77.Thm_Formalism_L2_Col_DecoSet_SameOn_smul
import Theorems.hex_a0.hex_86.Thm_Formalism_L2_Col_DecoSet_SameOn_of_smul
import Theorems.hex_7f.hex_47.Thm_Formalism_L2_Col_DecoF_mv_pos
import Theorems.hex_28.hex_22.Thm_Formalism_L2_Col_DecoF_mv_neg
import Theorems.hex_4b.hex_71.Thm_Formalism_L2_Col_DecoF_smul_deco
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_13.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_smul
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoF
theorem _root_.solution (g : UF E n × GLG E n SG × GLQ E n Q) (p : DecoF E n ST SG Q) (d' : DecoSet E n ST SG) :
    (g • p).mv ((g.1, g.2.1) • d') = g • p.mv d' := by
  by_cases h : DecoSet.SameOn Q p.deco d'
  · have h' : DecoSet.SameOn Q (g • p).deco ((g.1, g.2.1) • d') := by
      rw [DecoF.smul_deco]; exact h.smul _
    rw [DecoF.mv_pos h', DecoF.mv_pos h]
    apply Subtype.ext; apply Prod.ext
    · exact (DecoF.smul_deco g (p.repl d' h)).symm
    · rfl
  · have h' : ¬ DecoSet.SameOn Q (g • p).deco ((g.1, g.2.1) • d') := by
      rw [DecoF.smul_deco]; exact fun hh => h (DecoSet.SameOn.of_smul _ hh)
    rw [DecoF.mv_neg h', DecoF.mv_neg h]
end DecoF
end Formalism.L2.Col
