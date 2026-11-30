-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.intw_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:27:14.250753+00:00
-- url     : https://prove2.me/submissions/29ec0d27-8e65-4e26-b981-ea0638563d47

import Definitions.hex_be.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreCut
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_b2.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntertwinerStructure
import Definitions.hex_1b.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCGenToQQ
import Theorems.hex_22.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_trR_smul
import Theorems.hex_9b.hex_7c.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_actA_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par} {Bs : B.RealPlaceData P.k P.r Wp Wq}
  {e : M.Ty P → ℂ → (Wq →L[ℂ] Wp)}
variable (hsm : ∀ (Φ : Q.RadSp P.k P.r Bs.z Bs.z' Bs.π Bs.π') ρ,
      rawR P Bs.μsec e (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) ρ ∈ MA.smSub P.r P.TT)
include hsm
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution : Intw P Bs e 0 0 := by
  intro Φ
  show trR P Bs e 0 = MA.actA P 0 (trR P Bs e Φ)
  rw [actA_zero]
  have h := trR_smul hsm 0 Φ
  rw [zero_smul, zero_smul] at h
  exact h
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
