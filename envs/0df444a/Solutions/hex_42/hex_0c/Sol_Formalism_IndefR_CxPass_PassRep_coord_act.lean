-- Prove2me | solution 1 for Formalism.IndefR.CxPass.PassRep.coord_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:50:02.679468+00:00
-- url     : https://prove2.me/submissions/1a4b60df-5bf8-4d0e-b42e-7ddabc6bddbe

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6c.hex_72.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassRep
import Theorems.hex_30.hex_47.Thm_Formalism_IndefR_CxPass_PassRep_mem_coord
import Theorems.hex_4f.hex_1c.Thm_Formalism_IndefR_CxPass_PassRep_actMat_coord
import Theorems.hex_31.hex_eb.Thm_Formalism_L2_DIV_BlockDat_mem_coord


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
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.IndefR.CxPass.PassRep
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0)
namespace Formalism.IndefR.CxPass.PassRep
theorem _root_.solution (Z : Submodule K B.S.Forms) (g : G) (hZ : ∀ f ∈ Z, B.r g f ∈ Z) (w : Fin B.S.dim → K)
    (hw : w ∈ B.coord Z) : (B.S.actMat B.r g).mulVec w ∈ B.coord Z := by
  rw [mem_coord] at hw ⊢
  rw [actMat_coord, LinearEquiv.symm_apply_apply]
  exact hZ _ hw
end Formalism.IndefR.CxPass.PassRep
