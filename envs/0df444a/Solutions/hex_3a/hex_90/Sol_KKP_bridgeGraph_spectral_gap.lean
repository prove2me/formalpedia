-- Prove2me | solution 1 for KKP.bridgeGraph_spectral_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:04:48.416055+00:00
-- url     : https://prove2.me/submissions/a446688e-705d-418d-b293-3f566705a500

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_dd.hex_07.Thm_KKP_bridgeGraph_spectral_lower_bound
public import Theorems.hex_29.hex_8d.Thm_CounterexampleCertificate_compression_gap_identity
public import Theorems.hex_6c.hex_48.Thm_CounterexampleCertificate_denominator_pos
public import Theorems.hex_b8.hex_a9.Thm_KKP_bridgeGraph_edge_count


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    (656 * (s : ℝ) ^ 2 - 1366 * (s : ℝ) + 62) /
        (3 * (37 * (s : ℝ) - 1) ^ 2) ≤
      BN.F ((bridgeGraph s).isHermitian_adjMatrix ℝ) -
        (4 / 3 : ℝ) * ((bridgeGraph s).edgeFinset.card : ℝ) := by
  have hr : (3 : ℝ) ≤ s := by exact_mod_cast hs
  rw [bridgeGraph_edge_count s (by omega)]
  push_cast
  have h := bridgeGraph_spectral_lower_bound s hs
  have hid := CounterexampleCertificate.compression_gap_identity (s : ℝ)
    (ne_of_gt (CounterexampleCertificate.denominator_pos _ hr))
  linarith
end KKP
