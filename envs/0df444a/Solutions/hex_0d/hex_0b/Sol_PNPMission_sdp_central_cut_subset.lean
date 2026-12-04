-- Prove2me | solution 1 for PNPMission.sdp_central_cut_subset
-- status  : ACCEPTED   (prove)
-- author  : @Frank Vega
-- created : 2026-12-03T13:31:49.590661+00:00
-- url     : https://prove2.me/submissions/10ff0a07-16ac-4951-9105-0caa5c5942d4

import Definitions.hex_69.hex_2b.Def_PNPMission_SDP_EllipsoidMethod
open Matrix MeasureTheory PNPMission.Ellipsoid

theorem solution {k : ℕ} (hk : 2 ≤ k) (c a : Fin k → ℝ) (L : Matrix (Fin k) (Fin k) ℝ)
    (hg : a ᵥ* L ≠ 0) :
    ell c L ∩ {x | a ⬝ᵥ (x - c) ≤ 0} ⊆ ell (nextCenter k c a L) (nextMatrix k a L) :=
  PNPMission.Ellipsoid.cut_subset hk c a L hg
