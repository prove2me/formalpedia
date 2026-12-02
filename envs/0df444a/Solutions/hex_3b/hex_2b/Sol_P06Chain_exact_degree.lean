-- Prove2me | solution 1 for P06Chain.exact_degree
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T14:50:18.170837+00:00
-- url     : https://prove2.me/submissions/542ffeb1-df29-40ac-b40a-6bc178128ae7

import Definitions.hex_8e.hex_b3.Def_P06Chain
import Theorems.hex_9f.hex_ba.Thm_P06Chain_degree_upper_bound
import Theorems.hex_a7.hex_d9.Thm_P06Chain_degree_lower_bound

open P06Chain

theorem solution :
    ∀ (n : Nat) (hn : 0 < n),
      ∃ C : Poly n,
        IsCertificate hn C ∧
        C.totalDegree ≤ proposedDegree n ∧
        ∀ D : Poly n,
          IsCertificate hn D →
            proposedDegree n ≤ D.totalDegree := by
  intro n hn
  obtain ⟨p, hp, hd⟩ := P06Chain.degree_upper_bound n hn
  exact ⟨p, hp, hd, P06Chain.degree_lower_bound n hn⟩
