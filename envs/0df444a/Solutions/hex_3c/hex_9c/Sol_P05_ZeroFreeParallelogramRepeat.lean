-- Prove2me | solution 1 for P05_ZeroFreeParallelogramRepeat
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:02:42.849589+00:00
-- url     : https://prove2.me/submissions/3443716d-2627-4bd0-ac19-ce5de11ca97b

import Definitions.hex_cf.hex_51.Def_P05_ZeroFreeParallelogramModel

open P13A.P05

theorem solution : P13A.P05.Statement := by
  intro a b c ha hb hc hd
  obtain ⟨a₀,a₁⟩ := a
  obtain ⟨b₀,b₁⟩ := b
  obtain ⟨c₀,c₁⟩ := c
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;>
    cases c₀ <;> cases c₁ <;> simp_all [zero, add, Bool.xor]

#print axioms solution
