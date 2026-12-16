-- Prove2me | solution 1 for GlobalTheory.Fc.exists_part_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:58.886871+00:00
-- url     : https://prove2.me/submissions/cb3a8f14-b2a2-4473-97fe-6bc128ca7eec

import Mathlib
import Definitions.hex_95.hex_54.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ColumnCompatibleSelection
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_1c.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RowSideOfCompatibleThetaPair
import Definitions.hex_d1.hex_53.Def_Formalism_LocalToGlobal_IndefiniteReal_NonzeroIndexPlaceIndepConstants
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.EX GlobalTheory.EX.OB
open GlobalTheory GlobalTheory.Fc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {O : Obj D} {c : ℝ}
namespace GlobalTheory.Fc
theorem _root_.solution (p : Ind.Part D O c) (C : GlobalTheory.Cp.SquareIntegrableColumnsCompatible p.R.T p.P) (hD : p.Dcf = C.c.face) (hS : HEq p.Spf C.Sp) :
    ∃ (b : Bundle D O c) (t : b.Comparison₂), b.part t = p := by
  revert C
  obtain ⟨R, S, P, pin, DH, Dcf, Spf, ok1, B, Rr, psi, pins, muDef, recPins⟩ := p
  show ∀ C : GlobalTheory.Cp.SquareIntegrableColumnsCompatible R.T P, Dcf = C.c.face → HEq Spf C.Sp → _
  intro C hD hS
  subst hD
  obtain rfl := eq_of_heq hS
  exact ⟨⟨R, S, P, pin, DH, C, B⟩, ⟨Rr, psi, ⟨muDef⟩, pins, recPins⟩, rfl⟩
end GlobalTheory.Fc
