-- Prove2me | solution 1 for KKP.witnessPlane_compression_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:03:00.592235+00:00
-- url     : https://prove2.me/submissions/7efe6b6a-b409-4a97-b1bf-383264207a2e

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_5b.hex_79.Thm_KKP_positive_two_by_two
public import Theorems.hex_8c.hex_16.Thm_KKP_witnessPlane_compression
public import Theorems.hex_18.hex_16.Thm_KKP_compressionOffDiagonal_sq
public import Theorems.hex_aa.hex_a7.Thm_CounterexampleCertificate_compression_determinant_pos


set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    ((witnessPlane s)ᵀ * (bridgeGraph s).adjMatrix ℝ * witnessPlane s).PosSemidef := by
  have hr : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hd := CounterexampleCertificate.compression_determinant_pos (s : ℝ) hr
  rw [witnessPlane_compression s hs]
  apply positive_two_by_two
  · have : 0 < (s : ℝ) := by linarith
    positivity
  · rw [compressionOffDiagonal_sq s hs]
    exact hd.le
end KKP
