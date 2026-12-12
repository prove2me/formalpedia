-- Prove2me | solution 1 for SP4Compression.cellCompressible_sphereMap_nullhomotopic
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-12T11:54:56.961157+00:00
-- url     : https://prove2.me/submissions/0d1c847a-6782-49e5-9b31-697a7866a4be
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_1d.hex_86.Def_SP4Compression
import Definitions.hex_60.hex_38.Def_OAIQWUFI001
import Theorems.hex_17.hex_fc.Thm_SP4Compression_cellCompressible_pathConnected
import Theorems.hex_3f.hex_e7.Thm_SP4Compression_cellCompressible_all_basepoints
import Theorems.hex_e8.hex_1f.Thm_SP4Compression_sphereMap_nullhomotopic_of_cellCompressible_all

set_option autoImplicit false

universe v

-- 目标 formal_statement（逐字匹配 SP4Compression.cellCompressible_sphereMap_nullhomotopic）
theorem solution (Y : Type v) [TopologicalSpace Y] (y : Y)
    (hcell : SP4Compression.CellCompressible Y y) :
    ∀ n (a : C(OAI.UniversalFInfinity.Cellular.Sphere n, Y)),
      ∃ z : Y, Nonempty (a.Homotopic (ContinuousMap.const _ z)) := by
  -- 真证：hcell 的 0 维部分就是路径连通性。
  have hpath : PathConnectedSpace Y :=
    SP4Compression.cellCompressible_pathConnected Y y hcell
  -- 换基点：压缩性从 y 传播到所有点（开放子节点）。
  have hall : ∀ y' : Y, SP4Compression.CellCompressible Y y' :=
    SP4Compression.cellCompressible_all_basepoints Y y hcell hpath
  -- 处处压缩 ⇒ 球面映射零伦（开放子节点）。
  exact SP4Compression.sphereMap_nullhomotopic_of_cellCompressible_all Y hall
