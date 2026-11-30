-- Prove2me | Definitions.hex_f2.hex_74.Def_Submission_Weighted_Global_LightTernaryGlobalPrelude
-- name    : Submission_Weighted_Global_LightTernaryGlobalPrelude
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T13:31:25.372338+00:00
-- url     : https://prove2.me/theorems/f27457dc-e7a5-4c66-8464-bfc39a5ffbb8
-- title:
--   Light Ternary Global Prelude
-- statement:
--   Definitions and structural lemmas for Light Ternary Global Prelude, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryGlobalPrelude.lean

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_8b.hex_7b.Def_Submission_Weighted_Global_LightTernaryDimensions
import Definitions.hex_cc.hex_41.Def_Submission_Weighted_Global_LightExtensionBackendSetup
import Definitions.hex_5d.hex_cf.Def_Submission_ThreeSum_LightScales
import Theorems.hex_f2.hex_2e.Thm_Light_Ends_call
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_48.hex_55.Thm_Light_Ends_store

set_option autoImplicit false
noncomputable section
namespace ThreeSum.LightWeightedGlobalGlobalPrelude
open Light
def dimensionsLibrary (M b p K : ℕ) : Program :=
  ReportingHostRelocation.program LightScales.program (LightWeightedGlobalDimensions.program M b p K)
def backendLibrary (M b p K : ℕ) : Program :=
  ReportingHostRelocation.program (dimensionsLibrary M b p K) LightWeightedGlobalExtensionBackendSetup.program
def libraries (M b p K : ℕ) : Program :=
  ReportingHostRelocation.program (backendLibrary M b p K) LightNatPower.program
def body (baseM b p K κ : ℕ) : Stmt :=
  .call 48 [v 0,k κ] 2 ;;
  .set 3 (v 1 +' k 10) ;;
  .set 4 (v 3 +' k 19) ;;
  .set 9 (v 4 +' k 4) ;;
  .call 0 [v 0,v 3] 18 ;;
  .call 5 [v 0,v 2,v 4] 18 ;;
  .set 5 (M (v 4)) ;;
  .set 6 (M (v 4 +' k 1)) ;;
  .set 7 (M (v 4 +' k 2)) ;;
  .set 8 (M (v 4 +' k 3)) ;;
  .call 47 [k p,v 7,v 8,v 6,v 9] 10 ;;
  .set 11 (v 8 *' v 8) ;;
  .set 12 (v 6 +' k 2) ;;
  .set 13 (v 9 +' k 4 *' v 7 +' k 11 +' v 11 +' v 11 *' v 12) ;;
  .set 14 (v 7 +' k p +' v 8 +' v 6 +' k 2) ;;
  .call 48 [v 14,k 6] 15 ;;
  .set 16 (v 9 +' k 100000000 *' v 15) ;;
  .store (v 1) (v 0) ;;
  .store (v 1 +' k 1) (v 2) ;;
  .store (v 1 +' k 2) (v 5) ;;
  .store (v 1 +' k 3) (v 6) ;;
  .store (v 1 +' k 4) (v 7) ;;
  .store (v 1 +' k 5) (v 8) ;;
  .store (v 1 +' k 6) (v 3) ;;
  .store (v 1 +' k 7) (v 13) ;;
  .store (v 1 +' k 8) (v 16) ;;
  .store (v 1 +' k 9) (v 10) ;;
  .set 0 (v 1)
def program (M b p K κ : ℕ) : Program := libraries M b p K++[body M b p K κ]
def params (free : ℕ) :=free+10
def dimensions (free : ℕ) :=free+29
def backend (free : ℕ) :=free+33
def finish (free d p q J : ℕ) :=backend free+LightExtensionBackendLayout.reserve d p q J
def header (n U r J d p q free c : ℕ) : List ℤ :=
  [n,U,r,J,d,q,params free,LightExtensionBackendLayout.physical (backend free) d q J,
    finish free d p q J,c+1]
end ThreeSum.LightWeightedGlobalGlobalPrelude


