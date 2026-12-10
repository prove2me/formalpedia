-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.classLattice_eq_globalLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T08:22:38.673533+00:00
-- url     : https://prove2.me/submissions/43f423ac-8388-4013-8624-eb756a69518c

import Definitions.hex_a5.hex_76.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BrStmt
import Definitions.hex_d6.hex_45.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FiniteAdeleRingNontrivial
import Definitions.hex_7b.hex_32.Def_Formalism_LocalToGlobal_GlobalTheory_EqGlobOfHat
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_0c.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_FiniteClassSetOfFiniteIndex
import Definitions.hex_47.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_SelfDualPHolds
import Theorems.hex_45.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_Br_latLocGlob
import Theorems.hex_09.hex_32.Thm_Formalism_L2_GlobalTheoryTheory_Br_latS_of_mem
import Theorems.hex_f5.hex_96.Thm_latLocGlob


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
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (K : ClsPTied (D := D) u) (c : (D.fm u).clsP) :
    K.lat c = Formalism.UG.CS.globLat (K.y c).1 K.lev.Lb := by
  ext x
  constructor
  · intro hx
    exact (K.y_lat c _).1 (latS_of_mem _ x hx)
  · intro hx
    exact latLocGlob _ _ _ (K.lat c) (K.lat_fin c) x ((K.y_lat c _).2 hx)
end Formalism.L2.GlobalTheoryTheory.Br
