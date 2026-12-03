-- Prove2me | Definitions.hex_9a.hex_46.Def_LL_CritZeroGrid1201_EMApprox
-- name    : LL_CritZeroGrid1201_EMApprox
-- status  : Definition
-- author  : @dErrelict
-- created : 2026-12-03T00:41:31.990839+00:00
-- url     : https://prove2.me/theorems/9a46275c-d2cd-5217-911d-626c68b50b1b
-- title:
--   64-term Euler–Maclaurin approximation for modulus 13
-- statement:
--   The finite Euler–Maclaurin approximation formed from 64 Hurwitz terms for each residue, with the integral, endpoint, and first derivative corrections.
-- source:
--   https://prove2.me/theorems/dcdafa87-6b2a-50e2-a12d-4b6f18ade464 and https://prove2.me/theorems/efec3c91-2351-5be1-b423-5065b7a5bc08

import Mathlib

namespace LL_CritZeroGrid1201

noncomputable def gridEM (χ : DirichletCharacter ℂ 13) (s : ℂ) : ℂ :=
  (13 : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc (1 : ℕ) 13, χ (a : ZMod 13) *
    ((∑ n ∈ Finset.range 64, ((n : ℂ) + (a : ℂ) / 13) ^ (-s)) +
      (64 + (a : ℂ) / 13) ^ (1 - s) / (s - 1) +
      (64 + (a : ℂ) / 13) ^ (-s) / 2 +
      s * (64 + (a : ℂ) / 13) ^ (-s - 1) / 12)

end LL_CritZeroGrid1201


