-- Prove2me | Definitions.hex_ab.hex_ee.Def_LL_SemiprimeEnergy628_squareCharacterCoefficient
-- name    : LL_SemiprimeEnergy628_squareCharacterCoefficient
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T21:04:07.285516+00:00
-- url     : https://prove2.me/theorems/abee8de2-c4f8-5465-ac7f-cc69567edbe7
-- title:
--   Character twisted weight minus its model
-- statement:
--   For a Dirichlet character $\chi$ modulo $q$ and functions $w$, $M$ from naturals to complex numbers, the coefficient $w(m)\chi(m)$ minus $M(m)$ if $\chi$ is the trivial character, and minus $0$ otherwise.

import Mathlib

namespace LL_SemiprimeEnergy628

noncomputable section

open Real MeasureTheory
open scoped BigOperators
open scoped Classical

noncomputable def squareCharacterCoefficient {q : ℕ} (χ : DirichletCharacter ℂ q)
    (weight model : ℕ → ℂ) (m : ℕ) : ℂ :=
  weight m * χ m - if χ = 1 then model m else 0

end

end LL_SemiprimeEnergy628


