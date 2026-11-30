-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.lubinTateChar_lubinTateLimitGalEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:13:52.963564+00:00
-- url     : https://prove2.me/submissions/77db0799-4cd7-4f74-bd0d-d36ce05e1894

import Mathlib
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_38.hex_bc.Def_GroundTheory_LocalFields_ExamplesLaurent
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField Topology Filter
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
variable [IsSepClosed Ω]
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution (hf : IsLubinTateSeries π f) (u : 𝒪[K]ˣ) (n : ℕ) :
    lubinTateChar hπ hf n (lubinTateField_le_lubinTateLimit hπ hf n)
      (lubinTateLimitGalEquiv (Ω := Ω) hπ hf u) = unitsMk π n u :=
  lubinTateChar_lubinTateLimitAut hπ hf u n
end GroundTheory.LocalField.FormalGroup
