-- Prove2me | Definitions.hex_e1.hex_59.Def_SscTourSearch
-- name    : SscTourSearch
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:44:43.70747+00:00
-- url     : https://prove2.me/theorems/e15905ba-abc0-5e55-a97f-6082910258cb
-- title:
--   Searching a single sparse graph
-- statement:
--   Run the high-degree and quota scans in sequence and express their exact Boolean result.

import Definitions.hex_32.hex_36.Def_SscTourNative
import Definitions.hex_b8.hex_68.Def_SscTourPlan
import Definitions.hex_f1.hex_02.Def_SscTourCall

namespace Ssc.TourSearch

open D1 WordCode WordFunction TapeTask

def result (env : List Bool) := TourCall.anyAnswer (TourPlan.guessWidth env) (fun w=>TourNative.result (TourPlan.child env w))
def quotaBits (n : ℕ) := TourQuota.guessWidth (TourPlan.size n) (TourPlan.height n) (CoverParameters.groups (TourPlan.size n))
def quotaWord (n : ℕ) (j : ℕ) := AssignmentTask.cursor (quotaBits n) j
def outerWord (ctx : List Bool) (j : ℕ) := AssignmentTask.cursor (TourPlan.guessWidth ctx) j

@[simp] theorem bitsChild {n : ℕ} (E : Arcs (n+1)) (w : List Bool) :
    TourNative.bits (TourPlan.child (TourPlan.env (n+1) (TourReach.word E)) w)=quotaBits (n+1) := by
  rw [TourPlan.childEq,TourNative.bits,quotaBits,TourPlan.dimension (Nat.succ_pos n)]
  simp only [TourFields.nKey,TourFields.hKey,TourFields.zKey]

end Ssc.TourSearch


