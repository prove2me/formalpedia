-- Prove2me | solution 1 for FiniteFreeAnticommutator.d4_linear_interpolation_failure_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:44:23.122839+00:00
-- url     : https://prove2.me/submissions/c4e12c6f-0ef0-4db8-811d-3fce0375749b

theorem solution :
    let a : Int := 120; let b : Int := -240; let c : Int := 64; let d : Int := 16; let e : Int := 1
    let disc4 :=
      256 * a * a * a * e * e * e
      - 192 * a * a * b * d * e * e
      - 128 * a * a * c * c * e * e
      + 144 * a * a * c * d * d * e
      - 27 * a * a * d * d * d * d
      + 144 * a * b * b * c * e * e
      - 6 * a * b * b * d * d * e
      - 80 * a * b * c * c * d * e
      + 18 * a * b * c * d * d * d
      + 16 * a * c * c * c * c * e
      - 4 * a * c * c * c * d * d
      - 27 * b * b * b * b * e * e
      + 18 * b * b * b * c * d * e
      - 4 * b * b * b * d * d * d
      - 4 * b * b * c * c * c * e
      + b * b * c * c * d * d
    disc4 < 0 := by
  decide
