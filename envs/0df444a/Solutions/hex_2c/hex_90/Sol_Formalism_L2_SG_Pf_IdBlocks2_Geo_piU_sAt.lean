-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Geo.piU_sAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:10:41.006371+00:00
-- url     : https://prove2.me/submissions/eaef6b0f-37c9-4a89-9f99-4f4061abf99f

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_99.hex_2a.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_sAt_mem
import Theorems.hex_13.hex_2f.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_matW_sAt_self
import Theorems.hex_c4.hex_a0.Thm_Formalism_L2_SG_Pf_IdBlocks2_Geo_matW_sAt_ne
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open scoped Classical ComplexConjugate InnerProductSpace
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Geo
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.IdBlocks2.Geo
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.IdBlocks2.Geo
theorem _root_.solution (v : InfinitePlace X.B.I.F) (g : Matrix (Fin D.R.k) (Fin D.R.k) ℂ) (hg : gᴴ * g = 1)
    (x : ∀ w, X.Vloc u w) :
    X.piU u (sAt X u v g hg) (X.tensU u x) = X.tensU u (Function.update x v (X.piLoc u v g (x v))) := by
  rw [X.tensU_equiv u _ (sAt_mem X u v g hg) x]
  congr 1
  funext w
  by_cases hw : w = v
  · subst hw
    rw [matW_sAt_self, Function.update_self]
  · rw [matW_sAt_ne X u v w hw, Function.update_of_ne hw, (X.piLoc_type u w).2.2.1.1.1]
    rfl
end Formalism.L2.SG.Pf.IdBlocks2.Geo
