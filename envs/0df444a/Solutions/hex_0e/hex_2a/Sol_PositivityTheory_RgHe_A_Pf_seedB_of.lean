-- Prove2me | solution 1 for PositivityTheory.RgHe.A.Pf.seedB_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:13:50.33225+00:00
-- url     : https://prove2.me/submissions/d105a195-1d2b-4ffa-bb29-b6e87fd2ab52

import Definitions.hex_35.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_BigProjP
import Definitions.hex_fa.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SeedBaseCases_SeedBOf
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.A PositivityTheory.RgHe.A.Pf
namespace PositivityTheory.RgHe.A.Pf
theorem _root_.solution : PositivityTheory.RgHe.Seed → PositivityTheory.RgHe.Occ → PositivityTheory.RgHe.A.SchurEigenProjectionExists := by
  intro hS hO n ε lam ε' mu B e H H' _ _ _ _ _ _ π σ ν hν hF hP hπ hσ hW
  have hG : PositivityTheory.RgHe.Gp ε lam ε' mu e :=
    ⟨hF, hP.two, hP.neg, hP.le, hP.hc, hP.hc', hP.gap, hP.gap'⟩
  have hj := hO n ε lam ε' mu e hG hW H H' π σ hπ hσ
  exact hS n ε lam ε' mu e hG H H' π σ ν hν hπ hσ hj
end PositivityTheory.RgHe.A.Pf
