-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.suN_cartan_berger_strict_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:33:37.764138+00:00
-- url     : https://prove2.me/submissions/c1514bf4-dfb7-498b-8f72-2ef01fc9300a

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (N lam p q : Int)
    (hN : 2 ≤ N) (hlam : 0 < lam) (hq : 0 < q)
    (hlo : (N * N - 2 * N + 4) * q < 2 * N * p)
    (hhi : 2 * p < (N + 2) * q) :
    let dP_hom := 4 * N * p * p - (4 * (N + 2) * lam + 6 * N * N) * p * q
                  + (2 * (N + 2) * (N + 2) * lam + 2 * N * (N - 1) * (N + 2)) * q * q
    (lam * dP_hom - suNCartanBergerHom N lam p q =
      (N + 2) * lam * lam * q * ((N + 2) * q - 2 * p)
      + (N - 1) * q * (2 * N * p - (N * N - 2 * N + 4) * q)) ∧
    (0 < lam * dP_hom - suNCartanBergerHom N lam p q) := by
  have ht1 : 0 < ((N + 2) * lam * lam * q) * ((N + 2) * q - 2 * p) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hlam) hlam) hq) (by omega)
  have ht2 : 0 < ((N - 1) * q) * (2 * N * p - (N * N - 2 * N + 4) * q) :=
    Int.mul_pos (Int.mul_pos (by omega) hq) (by omega)
  refine ⟨by unfold suNCartanBergerHom; grind, ?_⟩
  have heq :
      lam * (4 * N * p * p - (4 * (N + 2) * lam + 6 * N * N) * p * q
             + (2 * (N + 2) * (N + 2) * lam + 2 * N * (N - 1) * (N + 2)) * q * q)
      - suNCartanBergerHom N lam p q =
      ((N + 2) * lam * lam * q) * ((N + 2) * q - 2 * p)
      + ((N - 1) * q) * (2 * N * p - (N * N - 2 * N + 4) * q) := by
    unfold suNCartanBergerHom; grind
  omega
