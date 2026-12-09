-- Prove2me | Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch
-- name    : DynApproxIdx_Main_NativeInitDispatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:34:19.828325+00:00
-- url     : https://prove2.me/theorems/5f8ec328-ad63-5f89-aab9-d4016492ad28
-- title:
--   The saved input and control transfer of a suspended source initialization
-- statement:
--   Starting with a saved header and a represented source initialization, the deployed controller executes a prefix of source instructions. With zero service credit it can exhaust the allocated slice and save the exact remaining header and PC. With service credit it can continue to the first completed source state. The proof bounds the physical time by (n+1)(|R|+48) for n source steps, accounts for every source coin, preserves every other bank and supplies a source-space bound at each physical prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The serialized initialization lane during two-phase rebuilding.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage
namespace DynApproxIdx.Main.NativeFIFO.InitDispatch
open DynBrooks LaunchImage
/-- The suffix of the two-word initialization header, saved when a source
initializer reaches its per-round instruction quota before service starts. -/
def Saved {w} (c : BankConfig w) (xs : List ℕ) : Prop :=
  xs.length≤3 ∧ c.cpu.mem Reg.bgPending=BitVec.ofNat w xs.length ∧ ∀ i<xs.length,c.cpu.mem (Reg.bgTag+i)=BitVec.ofNat w (xs[i]?.getD 0)
/-- The initializer has its header loaded and its source-step budget ready. -/
noncomputable def loadImage {w} (a : Image w) := execute a (bgToJob++[copy Reg.remaining Reg.initQuota])
/-- The next initializer action, chosen from the per-round budget and the
credit for background service. -/
def action (q service : ℕ) (b : Fin 3) : Label := if q=0 ∧ service=0 then .sweep else .initImage b
end DynApproxIdx.Main.NativeFIFO.InitDispatch


