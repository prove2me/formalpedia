-- Prove2me | solution 1 for GKSLClosureThermalRicci.heat_bath_d3_4x4_schur_determinant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:06:02.073558+00:00
-- url     : https://prove2.me/submissions/84aee36d-4ff7-4ae5-ab1a-c4c5b8cb6838

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0
import Theorems.hex_6b.hex_33.Thm_GKSLClosureThermalRicci_det4_sym_block_formula

open GKSLClosureThermalRicci

theorem solution (p0 p1 p2 k : Int) :
    let m00 := 2 * p0 * p1 + p0 * p2 + p1 * p2
    let m01 := p0 * p1 + p0 * p2
    let m02 := 2 * p0 * p1
    let m03 := 2 * p0 * p2
    let m11 := p0 * p1 + 2 * p0 * p2 + p1 * p2
    let m22 := 3 * p0 * p1 + p1 * p1 + 3 * p1 * p2 - 2 * k * p1
    let m23 := -2 * p1 * p2
    let m33 := 3 * p0 * p2 + 3 * p1 * p2 + p2 * p2 - 2 * k * p2
    (m00 * m11 - m01 * m01 = D_hb p0 p1 p2) ∧
    (det4 m00 m01 m02 m03
          m01 m11 m02 m03
          m02 m02 m22 m23
          m03 m03 m23 m33
     = p1 * p2 * (3 * (p0 + p1 + p2) - 2 * k) * (N_hb p0 p1 p2 - 2 * k * D_hb p0 p1 p2)) := by
  dsimp only
  have hD : (2 * p0 * p1 + p0 * p2 + p1 * p2) * (p0 * p1 + 2 * p0 * p2 + p1 * p2)
      - (p0 * p1 + p0 * p2) * (p0 * p1 + p0 * p2) = D_hb p0 p1 p2 := by
    simp only [D_hb]; grind
  refine ⟨hD, ?_⟩
  rw [det4_sym_block_formula, hD]
  -- Factor out p1 * p2 from both terms before invoking grind:
  have hA : (3 * p0 * p1 + p1 * p1 + 3 * p1 * p2 - 2 * k * p1) *
            (3 * p0 * p2 + 3 * p1 * p2 + p2 * p2 - 2 * k * p2)
            - (-2 * p1 * p2) * (-2 * p1 * p2)
      = p1 * p2 * ((3 * p0 + p1 + 3 * p2 - 2 * k) * (3 * p0 + 3 * p1 + p2 - 2 * k) - 4 * p1 * p2) := by
    grind
  have hB : 2 * (2 * p0 * p1) * (2 * p0 * p2) * (-2 * p1 * p2)
            - (2 * p0 * p1) * (2 * p0 * p1) * (3 * p0 * p2 + 3 * p1 * p2 + p2 * p2 - 2 * k * p2)
            - (2 * p0 * p2) * (2 * p0 * p2) * (3 * p0 * p1 + p1 * p1 + 3 * p1 * p2 - 2 * k * p1)
      = -4 * (p1 * p2) * (p0 * p0 * (p1 * (3 * p0 + 3 * p1 + p2 - 2 * k)
                                     + p2 * (3 * p0 + p1 + 3 * p2 - 2 * k)
                                     + 4 * p1 * p2)) := by
    grind
  have hS : (2 * p0 * p1 + p0 * p2 + p1 * p2) + (p0 * p1 + 2 * p0 * p2 + p1 * p2)
            - 2 * (p0 * p1 + p0 * p2)
      = p0 * p1 + p0 * p2 + 2 * p1 * p2 := by
    grind
  rw [hA, hB, hS]
  have hmain :
      D_hb p0 p1 p2 * ((3 * p0 + p1 + 3 * p2 - 2 * k) * (3 * p0 + 3 * p1 + p2 - 2 * k) - 4 * p1 * p2)
      - 4 * (p0 * p1 + p0 * p2 + 2 * p1 * p2) *
        (p0 * p0 * (p1 * (3 * p0 + 3 * p1 + p2 - 2 * k)
                    + p2 * (3 * p0 + p1 + 3 * p2 - 2 * k)
                    + 4 * p1 * p2))
      = (3 * (p0 + p1 + p2) - 2 * k) * (N_hb p0 p1 p2 - 2 * k * D_hb p0 p1 p2) := by
    -- Split by powers of k (quadratic in k -> 3 clean degree-5/6 identities!):
    have hk2 : 4 * D_hb p0 p1 p2 = 4 * D_hb p0 p1 p2 := rfl
    have hk1 : -2 * (6 * p0 + 4 * p1 + 4 * p2) * D_hb p0 p1 p2
               + 8 * (p0 * p1 + p0 * p2 + 2 * p1 * p2) * (p0 * p0 * (p1 + p2))
        = -2 * N_hb p0 p1 p2 - 6 * (p0 + p1 + p2) * D_hb p0 p1 p2 := by
      simp only [N_hb, D_hb]; grind
    have hk0 : D_hb p0 p1 p2 * ((3 * p0 + p1 + 3 * p2) * (3 * p0 + 3 * p1 + p2) - 4 * p1 * p2)
               - 4 * (p0 * p1 + p0 * p2 + 2 * p1 * p2) *
                 (p0 * p0 * (p1 * (3 * p0 + 3 * p1 + p2) + p2 * (3 * p0 + p1 + 3 * p2) + 4 * p1 * p2))
        = 3 * (p0 + p1 + p2) * N_hb p0 p1 p2 := by
      simp only [N_hb, D_hb]; grind
    grind
  calc
    D_hb p0 p1 p2 * (p1 * p2 * ((3 * p0 + p1 + 3 * p2 - 2 * k) * (3 * p0 + 3 * p1 + p2 - 2 * k) - 4 * p1 * p2))
    + (p0 * p1 + p0 * p2 + 2 * p1 * p2) *
      (-4 * (p1 * p2) * (p0 * p0 * (p1 * (3 * p0 + 3 * p1 + p2 - 2 * k)
                                    + p2 * (3 * p0 + p1 + 3 * p2 - 2 * k)
                                    + 4 * p1 * p2)))
      = p1 * p2 * (
          D_hb p0 p1 p2 * ((3 * p0 + p1 + 3 * p2 - 2 * k) * (3 * p0 + 3 * p1 + p2 - 2 * k) - 4 * p1 * p2)
          - 4 * (p0 * p1 + p0 * p2 + 2 * p1 * p2) *
            (p0 * p0 * (p1 * (3 * p0 + 3 * p1 + p2 - 2 * k)
                        + p2 * (3 * p0 + p1 + 3 * p2 - 2 * k)
                        + 4 * p1 * p2))) := by grind
    _ = p1 * p2 * ((3 * (p0 + p1 + p2) - 2 * k) * (N_hb p0 p1 p2 - 2 * k * D_hb p0 p1 p2)) := by
      rw [hmain]
    _ = p1 * p2 * (3 * (p0 + p1 + p2) - 2 * k) * (N_hb p0 p1 p2 - 2 * k * D_hb p0 p1 p2) := by
      grind
