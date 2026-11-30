-- Prove2me | solution 1 for Formalism.MainNotions.WeightFamilies.ClosedAbsoluteShare.fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:53:40.992073+00:00
-- url     : https://prove2.me/submissions/2a326d3e-24fb-48f8-b85c-e3ceb83c7f57

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_91.hex_1c.Def_Formalism_GelfandTransference_EnergyIdentity
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightFamilies
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped ComplexOrder
attribute [instance] Prov.fKO Prov.nfKO Prov.acgC Prov.modC Prov.fdC Prov.modOC Prov.towC
  Prov.acgF Prov.modF
namespace Formalism.MainNotions.WeightFamilies
namespace ClosedAbsoluteShare
theorem _root_.solution {𝒪 : ObjClass} {𝒞 : Formalism.MainNotions.FamClass} (h : ClosedAbsoluteShare 𝒪 𝒞) :
    ∀ CG AG : ℝ, ∃ C A : ℝ, ∀ CR Ck Ch Ah : ℝ, ∃ Cc Ac : ℝ,
      Formalism.MainNotions.Closed 𝒞 (fun Fm CH => PacketAlongFamilyInClass 𝒪 CG AG C A CR Ck Ch Ah Cc Ac Fm CH) := by
  obtain ⟨s, hs⟩ := h
  unfold Formalism.MainNotions.Closed at hs
  obtain ⟨ε1, hε1, hK⟩ := hs
  intro CG AG
  refine ⟨s.C CG AG, s.A CG AG, fun CR Ck Ch Ah => ⟨s.Cc CG AG CR Ck Ch Ah, s.Ac CG AG CR Ck Ch Ah, ?_⟩⟩
  unfold Formalism.MainNotions.Closed
  refine ⟨ε1, hε1, fun eps he1 he2 => ?_⟩
  obtain ⟨K, hK'⟩ := hK eps he1 he2
  exact ⟨K, fun Fm CH hC hL => hK' Fm CH hC hL CG AG CR Ck Ch Ah⟩
end ClosedAbsoluteShare
end Formalism.MainNotions.WeightFamilies
