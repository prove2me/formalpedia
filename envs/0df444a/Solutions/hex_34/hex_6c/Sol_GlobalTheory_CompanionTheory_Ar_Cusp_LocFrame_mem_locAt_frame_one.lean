-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame.mem_locAt_frame_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:50:23.285898+00:00
-- url     : https://prove2.me/submissions/3a54549b-dca8-477d-997f-91e162327fd4

import Mathlib
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_b2.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_SemilocalProjection_HidaSetting
import Definitions.hex_8c.hex_b9.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ExistsIntSmulIsAdicIntegralInTensorBasis
import Definitions.hex_07.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlaceEqOneOfNotMem
import Theorems.hex_d7.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_LocFrame_mem_locAt_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
variable {L : Type} [Field L] [NumberField L]
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
theorem _root_.solution {v : FinitePlace L} {x : Fin n → L} :
    x ∈ locAt v (frame (1 : Matrix (Fin n) (Fin n) L)) ↔ ∀ i, v (x i) ≤ 1 := by
  rw [mem_locAt_frame]
  simp
end GlobalTheory.CompanionTheory.Ar.Cusp.LocFrame
