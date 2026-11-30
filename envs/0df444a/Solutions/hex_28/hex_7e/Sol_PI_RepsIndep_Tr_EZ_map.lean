-- Prove2me | solution 1 for PI.RepsIndep.Tr.EZ_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:36:51.231938+00:00
-- url     : https://prove2.me/submissions/3fa26ab4-5b75-46dc-832a-26b3624e4808

import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
import Definitions.hex_c8.hex_e5.Def_Formalism_PeriodIntegrals_RepsIndep
import Definitions.hex_58.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_FrameOKMap
import Theorems.hex_c5.hex_66.Thm_PI_RepsIndep_Tr_FrameOK_map
import Theorems.hex_99.hex_86.Thm_PI_RepsIndep_Tr_AdmWit_map
import Theorems.hex_af.hex_e6.Thm_PI_RepsIndep_Tr_IsGeneric_map
import Theorems.hex_a6.hex_0a.Thm_PI_RepsIndep_Tr_IsLift_map
import Theorems.hex_b0.hex_be.Thm_PI_RepsIndep_Tr_Zhat_mapF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.UniformConstantsAndStatements
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace PI.RepsIndep.Tr
theorem _root_.solution {T T' : D.host.E} {γ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    {Λ : Cnt.LatV D} {F : LFlag (Lat.hS D) D.R.rS T} {Z : Cnt.GramM D} {F' : LFlag (Lat.hS D) D.R.rS T'}
    (h : F' ∈ EZ D T' Λ F Z) : mapL γ hγ F' ∈ EZ D T' (Formalism.HermitianLatticesTheory.gmap γ Λ) (mapL γ hγ F) Z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, IsGeneric_map hγ h2, ?_⟩
  · unfold IsNormFrame at h1 ⊢
    obtain ⟨k1, k2, k3⟩ := h1
    exact ⟨IsLift_map hγ k1, AdmWit_map hγ k2, FrameOK_map hγ k3⟩
  · subst h3
    unfold ZhatL
    exact Zhat_mapF hγ F.fl F'.fl
end PI.RepsIndep.Tr
