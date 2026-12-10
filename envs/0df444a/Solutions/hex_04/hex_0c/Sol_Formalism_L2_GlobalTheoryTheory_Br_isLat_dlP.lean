-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.isLat_dlP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T09:48:24.971207+00:00
-- url     : https://prove2.me/submissions/b253c9e4-5297-4ae3-ad11-cc41c7894e41

import Definitions.hex_a5.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrStmt
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_7b.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_EqGlobOfHat
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
import Theorems.hex_a3.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_Br_gramP_det_unit
import Theorems.hex_ad.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_dual_le_bnd
import Theorems.hex_8d.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_dual_span
import Theorems.hex_17.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_fg_of_le_bnd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix
open scoped TensorProduct
open IsDedekindDomain
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (D : D7) (M : Submodule (𝓞 D.host.E) (Fin (D.R.N D.R.m - 1) → D.host.E)) (hM : Comp.IsLat M) :
    Comp.IsLat (Comp.dl (sigD D) (gramP D) M) := by
  have hL : Submodule.IsLattice D.host.E M := ⟨Module.Finite.iff_fg.1 hM.1, hM.2⟩
  obtain ⟨d, hd, hle⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.dual_le_bnd (sigD D : D.host.E →+* D.host.E) (gramP D) (gramP_det_unit D) M hL
  exact ⟨Module.Finite.iff_fg.2 (Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.fg_of_le_bnd hd hle),
    Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.dual_span (sigD D : D.host.E →+* D.host.E) (gramP D) M hL⟩
end Formalism.L2.GlobalTheoryTheory.Br
