-- Prove2me | Definitions.hex_0d.hex_4e.Def_DynApproxIdx_Main_StaticRootImage
-- name    : DynApproxIdx_Main_StaticRootImage
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T11:01:16.04849+00:00
-- url     : https://prove2.me/theorems/0d4e3f39-c95a-5ca9-9afe-3fa9aa0b7a39
-- title:
--   Concrete root image and handle invocation
-- statement:
--   An image containing the full abstract terminal table and the serialized root tree immediately afterwards. The invocation prepares the input registers for the native root program.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_ec.hex_8d.Def_DynApproxIdx_Main_StaticRootOutput
set_option autoImplicit false
namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataCosts Fast

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataBuckets
open WeightedGroups

def layoutImage (m : ℕ → BitVec w) (lab : List ℕ) (db : List Entry) :=
  install (install m 128 (lab.length::lab)) (129+lab.length)
    (tapeOf w (129+lab.length) 0 (weights (Fast.groups db)))

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataBuckets
open S2

def invocation (x : Config w) (b : ℕ) (lab : List ℕ) (db : List Entry) (q h : ℕ) : Config w :=
  {x with pc := b, mem := fun i =>
    if i = 1 then BitVec.ofNat w (129+lab.length)
    else if i = 12 then BitVec.ofNat w db.length
    else if i = 13 then BitVec.ofNat w q
    else if i = 14 then BitVec.ofNat w h
    else if i = 15 then BitVec.ofNat w (Fast.ref db).length
    else layoutImage x.mem lab db i}

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM

namespace DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM
open DynBrooks (Config Instr)
open Native StaticRank
variable {w : ℕ}
open ErrataDivergence
open ErrataBuckets
open S2 WeightedGroups

end DynApproxIdx.Main.StaticErrataOracleIndex.RankRAM


