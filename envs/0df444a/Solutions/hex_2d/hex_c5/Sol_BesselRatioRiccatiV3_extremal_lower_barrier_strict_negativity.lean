-- Prove2me | solution 1 for BesselRatioRiccatiV3.extremal_lower_barrier_strict_negativity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:30:32.064207+00:00
-- url     : https://prove2.me/submissions/04a5965e-9e1b-44e9-a4ea-302759d54b73

theorem solution
    (n q xN sN : Int) (hn : 0 ≤ n) (hq : 0 < q) (hx : 0 < xN) (hs : 0 < sN)
    (hsq : sN * sN = (2 * n + 3 * q) * (2 * n + 3 * q) + xN * xN) :
    let d := 2 * q
    let nuN := 2 * n
    let aN := 2 * n + q
    let bN := 2 * n + 3 * q
    let b2N := bN * bN
    let rhsCleared :=
      (2 * nuN + d - 2 * aN) * xN * xN +
      ((2 * nuN + 2 * d) * aN - aN * aN - b2N) * sN +
      2 * b2N * (nuN + d - aN)
    (bN < sN) ∧
    (rhsCleared = -(2 * q * bN * (sN - bN))) ∧
    (rhsCleared < 0) := by
  have hbpos : 0 < 2 * n + 3 * q := by omega
  have hsb : 2 * n + 3 * q < sN := by
    by_cases h : 2 * n + 3 * q < sN
    · exact h
    · have h1 : 0 ≤ ((2 * n + 3 * q) - sN) * ((2 * n + 3 * q) + sN) :=
        Int.mul_nonneg (by omega) (by omega)
      have h2 : 0 < xN * xN := Int.mul_pos hx hx
      grind
  have heq :
      (2 * (2 * n) + 2 * q - 2 * (2 * n + q)) * xN * xN +
      ((2 * (2 * n) + 2 * (2 * q)) * (2 * n + q) - (2 * n + q) * (2 * n + q) -
        (2 * n + 3 * q) * (2 * n + 3 * q)) * sN +
      2 * ((2 * n + 3 * q) * (2 * n + 3 * q)) * (2 * n + 2 * q - (2 * n + q)) =
      -(2 * q * (2 * n + 3 * q) * (sN - (2 * n + 3 * q))) := by
    grind
  refine ⟨hsb, heq, ?_⟩
  have hp : 0 < 2 * q * (2 * n + 3 * q) * (sN - (2 * n + 3 * q)) :=
    Int.mul_pos (Int.mul_pos (by omega) hbpos) (by omega)
  rw [heq]; omega
