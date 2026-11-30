-- Prove2me | Definitions.hex_9a.hex_b1.Def_Submission_Weighted_NearDigits
-- name    : Submission_Weighted_NearDigits
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T08:42:13.496149+00:00
-- url     : https://prove2.me/theorems/9ab1c469-3691-4423-b64b-99a87fd50b4a
-- title:
--   Near Digits
-- statement:
--   Definitions and structural lemmas for Near Digits, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/NearDigits.lean

import Definitions.hex_22.hex_14.Def_Submission_Weighted_Enumeration
import Definitions.hex_7b.hex_3f.Def_Submission_ThreeSum_LightTernaryRank
import Theorems.hex_f2.hex_2e.Thm_Light_Ends_call
import Theorems.hex_b6.hex_8e.Thm_Light_Ends_set
import Theorems.hex_48.hex_55.Thm_Light_Ends_store

set_option autoImplicit false
namespace ThreeSum.LightWeightedNearDigits
open Light ThreeSum.LightSubsetAddress
open ThreeSum.WeightedEnumeration (digitCost)
open ThreeSum.TernaryJointType ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
def roundBody (pDigit : ℕ) : Stmt :=
  .set 6 (k 2 *' (v 0 -' k 1 -' v 5)) ;;
  .set 7 (v 6 +' k 1) ;;
  .call pDigit [k 2 *' v 0,v 6,v 7,v 1,v 2] 8 ;;
  .ite (v 8 =' k 2) (.store (v 3 +' v 5) (k 1025))
    (.store (v 3 +' v 5) (k 512 *' v 8)) ;;
  .store (v 4 +' v 5) (k 1)
def body (pDigit : ℕ) : Stmt := .for 5 (v 0) (roundBody pDigit)
def time (N : ℕ) : ℕ := N*(LightTernaryCodes.digitTime (2*N)+240)+20
def Inv (μ : ℕ → ℤ) (N m powers caps active j : ℕ) (σ : State) : Prop :=
  ∃ lo hi dig : ℤ, ∃ ν : ℕ → ℤ,
    σ=⟨frame [N,m,powers,caps,active,j,lo,hi,dig],ν⟩ ∧
    SameOutside μ ν caps (active+N-caps) ∧
    (∀ i<j, ν (caps+i)=(digitCost (LightTernaryRank.digitAt N m i) : ℤ)) ∧
    (∀ i<j, ν (active+i)=1)
variable {lim : Limits} {P : Program}
end ThreeSum.LightWeightedNearDigits


