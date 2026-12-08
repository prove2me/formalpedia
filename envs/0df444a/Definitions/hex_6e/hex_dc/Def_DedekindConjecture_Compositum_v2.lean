-- Prove2me | Definitions.hex_6e.hex_dc.Def_DedekindConjecture_Compositum_v2
-- name    : DedekindConjecture_Compositum_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:01.904612+00:00
-- url     : https://prove2.me/theorems/6edc3a4e-fb79-5a10-a2a9-4ee4ccaf68a2
-- title:
--   Dedekind zeta compositum statement
-- statement:
--   States that for number fields $K$ and $M$ in the algebraic closure of $\mathbb{Q}$, the ratio of $\zeta_{K\sqcup M}\zeta_{K\sqcap M}$ to $\zeta_K\zeta_M$ agrees on $\mathrm{Re}(s)>1$ with an entire function.
-- source:
--   alpo.ge/statements_only, DedekindConjecture.lean:15

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace DedekindConjecture
open NumberField

def Compositum : Prop :=
  ∀ (K M : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField M]
    [NumberField ↥(K ⊔ M)] [NumberField ↥(K ⊓ M)],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re →
        g s * (dedekindZeta K s * dedekindZeta M s) = dedekindZeta ↥(K ⊔ M) s * dedekindZeta ↥(K ⊓ M) s


