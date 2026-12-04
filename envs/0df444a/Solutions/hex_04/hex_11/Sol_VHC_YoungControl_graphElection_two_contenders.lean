-- Prove2me | solution 1 for VHC.YoungControl.graphElection_two_contenders
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:25:43.602928+00:00
-- url     : https://prove2.me/submissions/53e60ff0-9b1f-4b89-b6ac-a32094a54788

import Theorems.hex_c7.hex_40.Thm_VHC_YoungControl_graphElection_complete
import Theorems.hex_60.hex_92.Thm_VHC_YoungControl_graphElection_auxiliary_cap
import Theorems.hex_0f.hex_e2.Thm_VHC_YoungControl_two_contenders

open VHC VHC.YoungControl

theorem solution (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    let (C,R,A,_,_) := graphElection V U E k v
    ∀ B : List (List ℕ), B.Sublist (R++A) → 2 ≤ B.length → ∀ sp sq : ℕ,
      IsYoungScore C.toFinset B 0 sp → IsYoungScore C.toFinset B 1 sq →
      (YoungWinner C.toFinset B 0 ↔ 2 ≤ sp ∧ sq ≤ sp) := by
  have hfull := graphElection_complete V U E k v
  have hcap := graphElection_auxiliary_cap V U E k v
  generalize graphElection V U E k v = x at hfull hcap ⊢
  rcases x with ⟨C,R,A,b,p⟩
  intro B hB hn sp sq hp hq
  exact two_contenders (fun w hw => hfull w (hB.subset hw)) hn hp hq
    (fun d hd hd0 hd1 W hW hw => hcap d hd hd0 hd1 W (hW.trans hB) hw)
