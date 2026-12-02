-- Prove2me | solution 1 for KKP.compressionOffDiagonal_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:59:17.001072+00:00
-- url     : https://prove2.me/submissions/6f8e8abf-3d31-4c49-be30-ee7262cccb98

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_6c.hex_48.Thm_CounterexampleCertificate_denominator_pos
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    compressionOffDiagonal s ^ 2 = 3 / (37 * (s : ℝ) - 1) := by
  have hs0 : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hr : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hd := CounterexampleCertificate.denominator_pos (s : ℝ) hr
  have hu : 0 ≤ 3 * (s : ℝ) := by positivity
  have hv : 0 ≤ (s : ℝ) * (37 * (s : ℝ) - 1) := mul_nonneg hs0.le hd.le
  simp only [compressionOffDiagonal, div_pow, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv]
  field_simp [ne_of_gt hs0, ne_of_gt hd]
end KKP
