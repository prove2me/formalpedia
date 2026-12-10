-- Prove2me | Definitions.hex_33.hex_19.Def_DynApproxIdx_Main_NativeSeedProbe
-- name    : DynApproxIdx_Main_NativeSeedProbe
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T09:29:38.176774+00:00
-- url     : https://prove2.me/theorems/33195e3d-29c8-52e9-a389-912944a6cc15
-- title:
--   Native interval membership in the global seed array
-- statement:
--   Given a physical array of seed positions and two inclusive endpoints, the word RAM computes the exact seed-probe Boolean and preserves the array. It uses at most seven plus eight times the number of midpoint probes in abstract commands, with a logarithmic bound on the number of probes, including empty arrays and unsuccessful searches.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1, binary searches for the two endpoints of a terminal prefix range.

import Definitions.hex_44.hex_2b.Def_DynApproxIdx_Main_NativeTerminalBisect
import Definitions.hex_53.hex_1d.Def_DynApproxIdx_Main_ReportingIntervals
namespace DynApproxIdx.Main.NativeSeedProbe
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
def key (j:ℕ):Expr:=.load (reg 48+reg j)
def compareMid:=Cmd.ifLt (key 62) (reg 50) (.set 22 0) (.set 22 1)
def last:=Cmd.ifLt (reg 60) (reg 49)
  (.ifLt (key 60) (reg 50) (.set 22 0) (.ifLt (reg 51) (key 60) (.set 22 0) (.set 22 1))) (.set 22 0)
def program:=cmds [.set 60 0,.set 61 (reg 49),NativeTerminalBisect.seek compareMid,last]
def scratch (j:ℕ):Prop:=j=22 ∨ j=60 ∨ j=61 ∨ j=62 ∨ j=63
def stored (base:ℕ) (keys:Array ℕ) (m:ℕ→ℕ):Prop:=∀i (h:i<keys.size),m (base+i)=keys[i]
structure Ready (base lo hi:ℕ) (keys:Array ℕ) (s:NatState):Prop where
  pointer:s.mem 48=base
  count:s.mem 49=keys.size
  lower:s.mem 50=lo
  upper:s.mem 51=hi
  data:stored base keys s.mem
end DynApproxIdx.Main.NativeSeedProbe


