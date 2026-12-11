-- Prove2me | Definitions.hex_49.hex_97.Def_Helfgott_B6ChunksA
-- name    : Helfgott_B6ChunksA
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T01:12:33.05089+00:00
-- url     : https://prove2.me/theorems/4997d375-5090-5cb3-bfcd-ec57d8464f15
-- title:
--   B6 region A: 16 kernel-checked chunks (31.521)
-- statement:
--   Kernel-checked chunk declarations (B6 region A: 16 kernel-checked chunks (31.521)), ported from Garald1/RSBounds HelfgottB6. Each chunk proves the exact rational cell test B6ChunksA true by decide +kernel.

import Definitions.hex_d6.hex_76.Def_Helfgott_B6Grid

/-! # (B.6) with `31.521`: region A in 16 chunks (one declaration each, to bound the kernel's
memory) -/

namespace RSBounds.HelfgottB6

theorem gA_00 : chunkA 0 (7 / 4) 0 = true := by decide +kernel

theorem gA_01 : chunkA 0 (7 / 4) 1 = true := by decide +kernel

theorem gA_02 : chunkA 0 (7 / 4) 2 = true := by decide +kernel

theorem gA_03 : chunkA 0 (7 / 4) 3 = true := by decide +kernel

theorem gA_04 : chunkA 0 (7 / 4) 4 = true := by decide +kernel

theorem gA_05 : chunkA 0 (7 / 4) 5 = true := by decide +kernel

theorem gA_06 : chunkA 0 (7 / 4) 6 = true := by decide +kernel

theorem gA_07 : chunkA 0 (7 / 4) 7 = true := by decide +kernel

theorem gA_08 : chunkA 0 (7 / 4) 8 = true := by decide +kernel

theorem gA_09 : chunkA 0 (7 / 4) 9 = true := by decide +kernel

theorem gA_10 : chunkA 0 (7 / 4) 10 = true := by decide +kernel

theorem gA_11 : chunkA 0 (7 / 4) 11 = true := by decide +kernel

theorem gA_12 : chunkA 0 (7 / 4) 12 = true := by decide +kernel

theorem gA_13 : chunkA 0 (7 / 4) 13 = true := by decide +kernel

theorem gA_14 : chunkA 0 (7 / 4) 14 = true := by decide +kernel

theorem gA_15 : chunkA 0 (7 / 4) 15 = true := by decide +kernel

end RSBounds.HelfgottB6


