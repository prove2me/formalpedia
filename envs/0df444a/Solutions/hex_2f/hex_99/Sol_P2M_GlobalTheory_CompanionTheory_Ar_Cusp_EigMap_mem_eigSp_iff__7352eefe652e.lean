-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Cusp_EigMap_mem_eigSp_iff__7352eefe652e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:52:54.982804+00:00
-- url     : https://prove2.me/submissions/74d1ad5e-d77c-4339-86c1-b9f8ce2d5a01

import Mathlib
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_64.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenComponentMapCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.EigMap
open GlobalTheory.CompanionTheory.Ar
variable {k V O : Type} [Field k] [AddCommGroup V] [Module k V] [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.EigMap
theorem _root_.solution (ρ : O →+* Module.End k V) (σ : O →+* k) (x : V) :
    x ∈ eigSp ρ σ ↔ ∀ a, ρ a x = σ a • x := by
  simp [eigSp, Submodule.mem_iInf, LinearMap.mem_ker, sub_eq_zero]
end GlobalTheory.CompanionTheory.Ar.Cusp.EigMap
