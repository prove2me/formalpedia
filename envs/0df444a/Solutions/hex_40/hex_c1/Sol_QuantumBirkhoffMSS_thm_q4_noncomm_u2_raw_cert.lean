-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_q4_noncomm_u2_raw_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:41:42.277748+00:00
-- url     : https://prove2.me/submissions/1e407c2d-1f26-4b11-b3b7-4100ba1ede87

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution :
    mat4FrobSq (mat4Sub (mat4Add (mat4Add rotB0 rotB1) (mat4Add rotB2 rotB3)) (mat4Id 50)) = 0 ∧
    mat4Tr rotB0 = 50 ∧ mat4Tr rotB1 = 50 ∧ mat4Tr rotB2 = 50 ∧ mat4Tr rotB3 = 50 ∧
    mat4FrobSq (mat4Comm rotB0 rotB2) = 180000 ∧
    mat4D4 rotB0 rotB1 rotB2 rotB3 = 781250 ∧
    (mat4FrobSq (rotH rotB0) + mat4FrobSq (rotH rotB1) +
     mat4FrobSq (rotH rotB2) + mat4FrobSq (rotH rotB3)) = 10000 := by
  decide
