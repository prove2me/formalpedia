-- Prove2me | solution 1 for Formalism.IndefR.CxPass.LevelOperators.opF_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:33:19.77275+00:00
-- url     : https://prove2.me/submissions/0694f524-64b3-470c-9da3-f434b21e8340

import Mathlib
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_5d.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPass
import Definitions.hex_f5.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_MemRangeAdjointOfKerStable
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_89.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfRangeAdjoint
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Theorems.hex_45.hex_2f.Thm_Formalism_IndefR_CxPass_LevelOperators_opF_eq_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open Formalism.IndefR.CxPass.LevelOperators
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
  {F : Type} [AddCommGroup F] [Module K F]
namespace Formalism.IndefR.CxPass.LevelOperators
theorem _root_.solution (r : Representation K G F) (g : G) : opF r (MonoidAlgebra.single g 1) = r g := by
  rw [opF_eq_lift, MonoidAlgebra.lift_single, one_smul]
end Formalism.IndefR.CxPass.LevelOperators
