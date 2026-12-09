-- Prove2me | solution 1 for HKOT23.FiniteDecoder.rational_walk_column_entries
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:53.408352+00:00
-- url     : https://prove2.me/submissions/733481d3-cb79-4312-af76-0ed115b29b11

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

set_option autoImplicit false
set_option linter.all false

theorem solution {d : ℕ} (L : ℕ) (W : Section5IntegerMatrix d)
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (hU : U.val = ((5:ℂ)^L)⁻¹ • W.toRational.toComplex) :
    ∀ i j, U.val i j = ((W.re i j:ℂ)+(W.im i j:ℂ)*Complex.I)/((5^L:ℕ):ℂ) := by
  intro i j
  rw [hU]
  simp only [Matrix.smul_apply,smul_eq_mul,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex,
    Rat.cast_intCast,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_comm]
