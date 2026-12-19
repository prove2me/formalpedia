-- Prove2me | Definitions.hex_ee.hex_4f.Def_P05_NonaffineTwistModel
-- name    : P05_NonaffineTwistModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:37:15.901741+00:00
-- url     : https://prove2.me/theorems/ee4f1519-756c-5a1f-a3ea-ae693c13169c
-- title:
--   A transposition and the XOR rectangle identity on three bits
-- statement:
--   Represent three-bit words by Fin 8. The map twist exchanges 0 and 1 and fixes all other words. The map partner sends x to x XOR 1. AffineXor f means that whenever z = x XOR y, one has f(z) = f(0) XOR f(x) XOR f(y). XOR is computed on the natural-number values of the words.
-- source:
--   Historical P13 workbench A/P05-nonaffine-twist-20261208T134300Z/Proof.lean (SHA-256 7318b36eb8d2cbc9b9ca6222598b96f0a581e4c66711bbd580edf04b464fa4f2), P05.involution, pairs, rectangle_failure and excludes_affine_xor. README.md cites research-archive/math-seats/live/2026-12-08/P05-20261208T133900Z.jsonl at e92f16bcaf3e0346798e114e30b14c72fbb9b62c. Injectivity and surjectivity are derived here from involution.

import Std

namespace P05

def twist (x : Fin 8) : Fin 8 :=
  if x = 0 then 1 else if x = 1 then 0 else x

def partner (x : Fin 8) : Fin 8 := ⟨x.val ^^^ 1, by
  have h : ∀ i : Fin 8, i.val ^^^ 1 < 8 := by decide
  exact h x⟩

def AffineXor (f : Fin 8 → Fin 8) : Prop :=
  ∀ x y z : Fin 8, z.val = x.val ^^^ y.val →
    (f z).val = (f 0).val ^^^ (f x).val ^^^ (f y).val

def Statement : Prop :=
  (∀ x, twist (twist x) = x) ∧
  (∀ x y, twist x = twist y → x = y) ∧
  (∀ y, ∃ x, twist x = y) ∧
  (∀ x, twist (partner x) = partner (twist x)) ∧
  (twist 6).val ≠ (twist 0).val ^^^ (twist 2).val ^^^ (twist 4).val ∧
  ¬ AffineXor twist

end P05


