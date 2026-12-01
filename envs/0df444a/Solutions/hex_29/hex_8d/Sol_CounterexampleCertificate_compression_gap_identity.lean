-- Prove2me | solution 1 for CounterexampleCertificate.compression_gap_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:59.342362+00:00
-- url     : https://prove2.me/submissions/56523d37-a944-4246-8012-9764715395f0

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate

set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate
namespace CounterexampleCertificate
theorem _root_.solution (s : ℝ) (hd : 37 * s - 1 ≠ 0) :
    (4 * s ^ 2 + ((114 * s - 6) / (37 * s - 1)) ^ 2 +
      6 / (37 * s - 1)) - (4 / 3 : ℝ) * (3 * s ^ 2 + 7) =
    (656 * s ^ 2 - 1366 * s + 62) / (3 * (37 * s - 1) ^ 2) := by
  let d := 37 * s - 1
  have hd' : d ≠ 0 := hd
  change (4 * s ^ 2 + ((114 * s - 6) / d) ^ 2 + 6 / d) -
    (4 / 3 : ℝ) * (3 * s ^ 2 + 7) =
    (656 * s ^ 2 - 1366 * s + 62) / (3 * d ^ 2)
  field_simp
  dsimp [d] at *
  nlinarith [sq_nonneg (37 * s - 1)]
end CounterexampleCertificate
