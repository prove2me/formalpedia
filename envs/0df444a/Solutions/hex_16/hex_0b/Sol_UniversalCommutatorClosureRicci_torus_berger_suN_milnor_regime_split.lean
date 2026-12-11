-- Prove2me | solution 1 for UniversalCommutatorClosureRicci.torus_berger_suN_milnor_regime_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:33:04.569466+00:00
-- url     : https://prove2.me/submissions/d0f87bed-3d5b-4489-87a7-536bdbcfe25d

import Definitions.hex_8f.hex_af.Def_UniversalCommutatorClosureRicci_8MPV18

open UniversalCommutatorClosureRicci

theorem solution (N lam : Int) (hN : 2 ≤ N) (hlam : 0 < lam) :
    (0 < (N + 2) * lam - 2 ↔ 2 < (N + 2) * lam) ∧
    (N = (N + 2) * lam - 2 ↔ lam = 1) ∧
    (N < (N + 2) * lam - 2 ↔ 1 < lam) := by
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro h
      have hfac : (N + 2) * (lam - 1) = 0 := by grind
      have hNpos : 0 < N + 2 := by omega
      cases Int.lt_trichotomy lam 1 with
      | inl hlt =>
        have : (N + 2) * (1 - lam) > 0 := Int.mul_pos hNpos (by omega)
        have : (N + 2) * (lam - 1) = -((N + 2) * (1 - lam)) := by grind
        omega
      | inr hge =>
        cases hge with
        | inl heq => exact heq
        | inr hgt =>
          have : (N + 2) * (lam - 1) > 0 := Int.mul_pos hNpos (by omega)
          omega
    · intro h; subst h; grind
  · constructor
    · intro h
      have heq : ((N + 2) * lam - 2) - N = (N + 2) * (lam - 1) := by grind
      have hNpos : 0 < N + 2 := by omega
      cases Int.lt_trichotomy lam 1 with
      | inl hlt =>
        have hneg : (N + 2) * (1 - lam) > 0 := Int.mul_pos hNpos (by omega)
        have : (N + 2) * (lam - 1) = -((N + 2) * (1 - lam)) := by grind
        omega
      | inr hge =>
        cases hge with
        | inl heq1 => subst heq1; omega
        | inr hgt => exact hgt
    · intro h
      have hpos : 0 < (N + 2) * (lam - 1) := Int.mul_pos (by omega) (by omega)
      have heq : ((N + 2) * lam - 2) - N = (N + 2) * (lam - 1) := by grind
      omega
