-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.mul_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:18:51.019364+00:00
-- url     : https://prove2.me/submissions/44b899c5-a24e-479a-b22f-056932db604b

theorem solution {a b : Int} (ha : a > 0) (hb : b > 0) : a * b > 0 := Int.mul_pos ha hb
