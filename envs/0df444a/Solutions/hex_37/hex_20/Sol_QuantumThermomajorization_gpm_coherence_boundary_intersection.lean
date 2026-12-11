-- Prove2me | solution 1 for QuantumThermomajorization.gpm_coherence_boundary_intersection
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:29:02.316351+00:00
-- url     : https://prove2.me/submissions/dcdd0c39-0d77-4d2d-852a-f0cfb1e1eed2

theorem solution (ga gb M : Int)
    (hgb : 0 < gb) (hgt : gb < ga) (hMlo : gb ≤ M) (hMhi : M ≤ ga) :
    let d := ga - gb
    let xn := ga * (M - gb)
    let yn := gb * (ga - M)
    0 < d ∧
    xn + yn = M * d ∧
    0 ≤ xn ∧ xn ≤ ga * d ∧
    0 ≤ yn ∧ yn ≤ gb * d ∧
    xn * yn = (ga * d - xn) * (gb * d - yn) := by
  have hd : 0 < ga - gb := by omega
  have hxn0 : 0 ≤ ga * (M - gb) := Int.mul_nonneg (by omega) (by omega)
  have hyn0 : 0 ≤ gb * (ga - M) := Int.mul_nonneg (by omega) (by omega)
  have hxn_hi : 0 ≤ ga * (ga - M) := Int.mul_nonneg (by omega) (by omega)
  have hyn_hi : 0 ≤ gb * (M - gb) := Int.mul_nonneg (by omega) (by omega)
  have hxd : ga * (ga - gb) - ga * (M - gb) = ga * (ga - M) := by grind
  have hyd : gb * (ga - gb) - gb * (ga - M) = gb * (M - gb) := by grind
  exact ⟨hd, by grind, hxn0, by omega, hyn0, by omega, by grind⟩
