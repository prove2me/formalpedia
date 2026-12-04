-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ooEquivar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:30:54.136224+00:00
-- url     : https://prove2.me/submissions/7554238f-fe02-4d3d-b42b-ca94c8f6aa72

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_22.hex_0c.Thm_Formalism_L2_SG_RealObj_InfCut_OO_equiv
import Theorems.hex_12.hex_ee.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_coe
import Theorems.hex_2f.hex_b8.Thm_Formalism_L2_SG_RealObj_InfCut_piIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.HidaSetting
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.SG.RealObj.InfCut
theorem _root_.solution (u u' : D.what₂.Word) : OOEquivar X u u' := by
  intro γ s hs s' hs'
  haveI := FiniteDimensional.complete ℂ (X.Vpi u)
  haveI := FiniteDimensional.complete ℂ (X.Vpi u')
  have hA : ∀ x, X.Wu u (s * x) = X.psiInfU u s • piIso X u s hs (X.Wu u x) :=
    fun x => (X.Wu_spec u).1 s hs x
  have hB : ∀ x, X.Wu u' (s' * x) = X.psiInfU u' s' • piIso X u' s' hs' (X.Wu u' x) :=
    fun x => (X.Wu_spec u').1 s' hs' x
  unfold OOinf
  rw [OO_equiv _ _ _ γ s s' _ _ (piIso X u s hs) (piIso X u' s' hs') hA hB, piIso_symm, piIso_coe]
end Formalism.L2.SG.RealObj.InfCut
