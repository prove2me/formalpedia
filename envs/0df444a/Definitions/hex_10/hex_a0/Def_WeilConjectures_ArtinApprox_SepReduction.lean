-- Prove2me | Definitions.hex_10.hex_a0.Def_WeilConjectures_ArtinApprox_SepReduction
-- name    : WeilConjectures_ArtinApprox_SepReduction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:28:59.311624+00:00
-- url     : https://prove2.me/theorems/10a0f083-edec-5b63-aae6-1cd97e9c586a
-- title:
--   Approximation hypothesis with separable residue fields
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. `ArtinApproxHypSep K` says: for every local ring $B$ essentially of finite type over $K$ with residue field finite and separable over $K$, the henselization $B^h$ satisfies `APIdeal` along $\mathfrak m_BB^h$.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d0.hex_9f.Def_WeilConjectures_ArtinApprox_Induction
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs
import Definitions.hex_05.hex_5e.Def_WeilConjectures_ArtinApprox_ReductionMain

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Approximation hypothesis with separable residue fields -/

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox.Sep

universe u

section SepCase

variable {K : Type u} [Field K]

/-- Approximation for henselizations of local `K`-algebras essentially of finite type with finite separable residue field. -/
def ArtinApproxHypSep (K : Type u) [Field K] : Prop :=
  ∀ (B : Type u) [CommRing B] [IsLocalRing B] [Algebra K B] [Algebra.EssFiniteType K B],
    Module.Finite K (ResidueField B) → Algebra.IsSeparable K (ResidueField B) →
    APIdeal (pairHenselization (maximalIdeal B))
      ((maximalIdeal B).map (algebraMap B (pairHenselization (maximalIdeal B))))

end SepCase

end WeilConjectures.ArtinApprox.Sep


