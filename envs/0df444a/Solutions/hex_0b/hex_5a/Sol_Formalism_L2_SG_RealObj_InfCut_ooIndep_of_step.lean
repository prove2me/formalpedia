-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ooIndep_of_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T12:02:44.866403+00:00
-- url     : https://prove2.me/submissions/a3d165bb-368d-4ffe-a3b4-c1a6e26f4fda

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Theorems.hex_82.hex_b4.Thm_Formalism_L2_SG_RealObj_InfCut_norm_psiInfU
import Theorems.hex_44.hex_26.Thm_Formalism_L2_SG_RealObj_InfCut_ooEquivar
import Theorems.hex_5f.hex_df.Thm_Formalism_L2_SG_RealObj_InfCut_hilbert_schmidt_unitary_conj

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
theorem _root_.solution (hDC : StepDiagDC) (u u' : D.what₂.Word) (sc : ℝ) : OOIndep X u u' sc := by
  intro c hc γ γ' h1 h2
  obtain ⟨s, hs, s', hs', rfl⟩ := hDC D X u u' sc c hc γ γ' h1 h2
  rw [ooEquivar X u u' γ s hs s' hs', hilbert_schmidt_unitary_conj X u u' _ s s' hs hs']
  rw [norm_mul, Complex.norm_conj, norm_psiInfU, norm_psiInfU, one_mul]
end Formalism.L2.SG.RealObj.InfCut
