-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.cert_coupled_L2_schur_and_parity_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:57:36.352391+00:00
-- url     : https://prove2.me/submissions/ff2c1aee-58c3-47c4-99a9-d0b1df913b8d

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
open SpatialZ2GibbsBridgeV2

theorem solution :
    let KtCoupled := dressedKernel (l2ClearedDressing 2) (l2IsingKernel 3 1)
    let KtDecoupled := dressedKernel (l2ClearedDressing 1) (l2IsingKernel 3 1)
    -- 1. Coupled (3,1,2) cleared by g^2=4: entry bounds 1 <= Kt <= 144 matching m_min=1/4, M_max=36
    (∀ i, i < 4 → ∀ j, j < 4 → 1 ≤ KtCoupled i j ∧ KtCoupled i j ≤ 144) ∧
    -- Constructive Schur contraction: 1 - (1/144)^2 = 20735/20736 < 1
    ((144 * 144 - 1 : Int) = 20735 ∧ (20735 : Int) < 20736) ∧
    -- Parity determinant & Perron polynomial bracket: 163 < lam0_cl < 164 on Tr=170, det=1024
    ((160 * 10 - 24 * 24 : Int) = (9 - 1) * (9 - 1) * 16) ∧
    ((163 * 163 - 170 * 163 + 1024 : Int) < 0 ∧ (164 * 164 - 170 * 164 + 1024 : Int) > 0) ∧
    -- 2. Decoupled (3,1,1): entry bounds 1 <= Kt <= 9, Schur = 80/81, full exact eigenvectors (16, 4, 8, 8)
    (∀ i, i < 4 → ∀ j, j < 4 → 1 ≤ KtDecoupled i j ∧ KtDecoupled i j ≤ 9) ∧
    ((9 * 9 - 1 : Int) = 80 ∧ (80 : Int) < 81) ∧
    (∀ i, i < 4 →
      matVec 4 KtDecoupled (fun k => l2Ep1 k + l2Ep2 k) i = 16 * (l2Ep1 i + l2Ep2 i) ∧
      matVec 4 KtDecoupled (fun k => l2Ep1 k - l2Ep2 k) i = 4 * (l2Ep1 i - l2Ep2 i) ∧
      matVec 4 KtDecoupled l2Em1 i = 8 * l2Em1 i ∧
      matVec 4 KtDecoupled l2Em2 i = 8 * l2Em2 i) := by
  decide
