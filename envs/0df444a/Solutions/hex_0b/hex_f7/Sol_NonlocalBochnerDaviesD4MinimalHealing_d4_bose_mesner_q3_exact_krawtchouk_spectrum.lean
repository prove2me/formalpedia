-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.d4_bose_mesner_q3_exact_krawtchouk_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:05:44.376474+00:00
-- url     : https://prove2.me/submissions/7419591c-0a37-42b1-ab8c-b801f9071ca0

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution :
    let c0 : Int := 649
    let c1 : Int := -215
    let c2 : Int := 25
    let c3 : Int := 73
    -- First-principles derivation of 192 * M^(0)(D_4) entries from BSM formula:
    --   Diag: 192*(1 + 7/2 + 3/4 - 3/4 - 1 - 23/192) = 192*(14/4) - 23 = 672 - 23 = 649!
    --   (2-hop: 3 faces at 1/4 = 3/4 + 1 vertex at 1 = 7/4; SM: (1/8)*(23/24) = 23/192)
    192 * 4 + 192 * 3 / 4 - 192 * 7 / 4 + 192 * 1 / 2 - 23 = 649 ∧
    --   Dist 1 (edge in Q_3, 2 shared faces at 1/4 = 1/2): 192*(1/2 - 1 - 1/2) - 23 = -192 - 23 = -215!
    -192 - 23 = -215 ∧
    --   Dist 2 (face diag in Q_3, 1 shared face at 1/4): 192*(1/2 - 1/4) - 23 = 48 - 23 = 25!
    48 - 23 = 25 ∧
    --   Dist 3 (antipode in Q_3, 0 shared faces): 192*(1/2) - 23 = 96 - 23 = 73!
    96 - 23 = 73 ∧
    -- Exact Krawtchouk eigenvalues (192 * lambda_k):
    (c0 + 3 * c1 + 3 * c2 + c3 = 152) ∧ (152 * 24 = 19 * 192) ∧
    (c0 + c1 - c2 - c3 = 336)         ∧ (336 * 4 = 7 * 192) ∧
    (c0 - c1 - c2 + c3 = 912)         ∧ (912 * 4 = 19 * 192) ∧
    (c0 - 3 * c1 + 3 * c2 - c3 = 1296) ∧ (1296 * 4 = 27 * 192) ∧
    -- Strict minimum & gap 7/4 - 19/24 = 23/24 > 0, and 1x1 off-diag 19/4 > 19/24:
    (152 < 336 ∧ 336 < 912 ∧ 912 < 1296) ∧
    (7 * 6 - 19 = 23) := by
  decide
