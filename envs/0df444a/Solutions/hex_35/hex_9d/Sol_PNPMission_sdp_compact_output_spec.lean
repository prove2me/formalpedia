-- Prove2me | solution 1 for PNPMission.sdp_compact_output_spec
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:59.925024+00:00
-- url     : https://prove2.me/submissions/0ee9c3d0-0536-4edd-952e-5331fb6d3cf7

import Definitions.hex_a3.hex_98.Def_PNPMission_SDP_SdpOutputRounding
open Matrix PNP.Gadget PNP.Semantics PNPMission.BHPZLink PNPMission.BHPZLink.SdpRepair

theorem solution {m : ℕ} (Ψ : Fin m → Clause ℕ) (hd : ∀ i, Distinct (Ψ i)) :
    Feasible (compactSdp Ψ) Ψ ∧ ∀ σ : ℕ → Bool,
      (9999/10000:ℚ)*(naeVal Ψ σ:ℚ) ≤ sdpVal (compactSdp Ψ) Ψ :=
  PNPMission.BHPZLink.SdpRepair.compactSdp_spec Ψ hd
