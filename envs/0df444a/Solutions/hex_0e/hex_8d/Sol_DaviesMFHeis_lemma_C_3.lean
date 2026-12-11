-- Prove2me | solution 1 for DaviesMFHeis.lemma_C_3
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T21:11:00.94036+00:00
-- url     : https://prove2.me/submissions/5c306dbc-546a-4f4c-b04f-cb703b2b8d85

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_6c.hex_f8.Thm_DaviesMFHeis_proposition_3_10

open DaviesMFHeis MFHeisGibbs

theorem solution (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n) (s s' : ℝ) (hs : s ∈ spins n)
    (hs' : s' ∈ spins n) (h1 : s' ≠ s - 1) (h2 : s' ≠ s) (h3 : s' ≠ s + 1) :
    Lcg β n s s' = 0 := by
  apply (DaviesMFHeis.proposition_3_10 β hβ n hn s s' hs hs').2.2.2
  · intro he
    apply h1
    linarith
  · intro he
    apply h3
    linarith
  · exact Ne.symm h2
