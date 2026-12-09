-- Prove2me | solution 1 for FrontierF134.kneser_three_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:24:18.703231+00:00
-- url     : https://prove2.me/submissions/7830a1e0-f28a-467d-89bd-bd87a7c3e17b

theorem solution (n : Nat) :
    3 ∣ (3 * (n - 5)) := ⟨n - 5, rfl⟩
