-- Prove2me | Definitions.hex_44.hex_fc.Def_Helfgott_B6ChunksBpos
-- name    : Helfgott_B6ChunksBpos
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T01:12:05.567764+00:00
-- url     : https://prove2.me/theorems/44fc76dc-d1d2-53f8-87b6-68fac2432dab
-- title:
--   B6 region B, s=1: 8 kernel-checked chunks (31.521)
-- statement:
--   Kernel-checked chunk declarations (B6 region B, s=1: 8 kernel-checked chunks (31.521)), ported from Garald1/RSBounds HelfgottB6. Each chunk proves the exact rational cell test B6ChunksBpos true by decide +kernel.

import Definitions.hex_d6.hex_76.Def_Helfgott_B6Grid

/-! # (B.6) with `31.521`: region B, s = 1, in 8 chunks (one declaration each, to bound the
kernel's memory) -/

namespace RSBounds.HelfgottB6

theorem gBpos_00 : chunkB (1) (-1) (1 / 4) (1 / 28) 0 = true := by decide +kernel

theorem gBpos_01 : chunkB (1) (-1) (1 / 4) (1 / 28) 1 = true := by decide +kernel

theorem gBpos_02 : chunkB (1) (-1) (1 / 4) (1 / 28) 2 = true := by decide +kernel

theorem gBpos_03 : chunkB (1) (-1) (1 / 4) (1 / 28) 3 = true := by decide +kernel

theorem gBpos_04 : chunkB (1) (-1) (1 / 4) (1 / 28) 4 = true := by decide +kernel

theorem gBpos_05 : chunkB (1) (-1) (1 / 4) (1 / 28) 5 = true := by decide +kernel

theorem gBpos_06 : chunkB (1) (-1) (1 / 4) (1 / 28) 6 = true := by decide +kernel

theorem gBpos_07 : chunkB (1) (-1) (1 / 4) (1 / 28) 7 = true := by decide +kernel

end RSBounds.HelfgottB6


