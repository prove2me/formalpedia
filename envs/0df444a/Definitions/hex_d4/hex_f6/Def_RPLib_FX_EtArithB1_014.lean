-- Prove2me | Definitions.hex_d4.hex_f6.Def_RPLib_FX_EtArithB1_014
-- name    : RPLib_FX_EtArithB1_014
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:03:12.068614+00:00
-- url     : https://prove2.me/theorems/d4f65443-0f92-5b12-b308-59e38e24b8a5
-- title:
--   Arithmetic monodromy of lisse Weil sheaves on the affine line and Frobenius elements, library file 014
-- statement:
--   File 014 of the library for the arithmetic monodromy of lisse Weil sheaves on the affine line: declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
--
--   **Formalization note.** One file of a library formalizing the arithmetic monodromy of lisse Weil sheaves of $\Lambda$-modules on $\mathbb A^1$ over an algebraically closed field $k$ algebraic over $\mathbb F_q$ (`EtSh Λ X`, sheaves on `X.smallEtaleTopology` with values in `ModuleCat Λ`): the étale fundamental group `Pi1 A K` = $\operatorname{Gal}(K_U/K)$ of the maximal extension unramified over $A$, the comparison `cmpA1` of $\pi_1(k[X])$ with the geometric fundamental group of $\mathbb A^1_{\mathbb F_q}$, the Frobenius conjugation `sigTA1`, the generic-stalk Frobenius `PhiU` of a Weil structure, the arithmetic monodromy representation `rhoArA1` (unique extension of the geometric monodromy with open kernel sending a Frobenius lift to `PhiU`), the specialization identification `spKL` of stalks at $k$-points with the generic stalk, and the agreement `charpoly_rhoArA1_of_isFrobPt`: a Frobenius element at the place of a point $x$ over $\mathbb F_{q^r}$ acts on the generic stalk with the characteristic polynomial of the stalk Frobenius `arithPtL` at $x$. It builds on the étale sheaf, compact support, proper base change, Weil sheaf and closed point libraries (`RPLib_FX_EtPBC_*`, `RPLib_FX_EtPBCB_*`, `RPLib_FX_EtPBCC1_*` ... `RPLib_FX_EtPBCC4_*`, `RPLib_FX_EtArithA_*`, `RPLib_FX_EtArithP_*`). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4 1/2), Rapport, §1-2; SGA 1, Exposé V (fundamental group); E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Springer (1988), Chapter I

import Mathlib
import Definitions.hex_1b.hex_88.Def_RPLib_FX_EtArithB1_013

/-!
# Arithmetic monodromy of lisse Weil sheaves on the affine line, library file 014

Declarations of the formalization of the arithmetic monodromy representation rhoArA1 of a lisse Weil
sheaf on A^1 over an algebraic closure of F_q (unique extension of the geometric monodromy with open
kernel sending a Frobenius lift to the generic-stalk Frobenius), the specialization identification of
stalks at k-points, and its agreement with Frobenius elements at places (charpoly_rhoArA1_of_isFrobPt),
re-hosted declaration by declaration from the library modules below, on top of the étale sheaf, compact
support, proper base change, Weil sheaf and closed point libraries RPLib_FX_EtPBC*, RPLib_FX_EtPBCC1..C4,
RPLib_FX_EtArithA_* and RPLib_FX_EtArithP_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_EtArith_B1_CurvD`: S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure
-/

set_option autoImplicit false

-- ===== S4.Def_RP_EtArith_B1_CurvD =====
section

/-!
# S4-EtArith-B1 (8) Curve, step C4: the pro-chart of `A¹_{𝔽_q}` inside the generic integral closure

`jA1 : K_U(𝔽_q[X]) → Ω_genS(k[X])` is `ι⁻¹` (EtPi1Geo's `iotaA1`), then `genEmb`, then `sepE`;
`jB : proChart 𝔽_q[X] → B = integralClosure k[X] Ω_genS` its restriction. Equivariance:
* `jB_cmp`: `jB (cmp(g) • b) = galB (conj g) (jB b)` for `g ∈ Gal(η)` (through `genToPi1`);
* `jB_phi`: `jB (φ • b) = twB (jB b)` (`twB` = `τ̃⁻¹` on `B`, `τ̃ = tauS (sigTA1 φ)`);
* `jB_alg`: on `𝔽_q[X]` it is `𝔽_q[X] → k[X] → B`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

namespace RamanujanPetersson.EtArithB1

open IntermediateField CurveCoh GalCover EtPi1Geo Lefschetz Polynomial
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtCompact.GenPt
  RamanujanPetersson.EtCompact.SpecLift

variable (p : ℕ) [Fact p.Prime] (Fq k FK : Type) [Field Fq] [Fintype Fq] [CharP Fq p] [Field k] [IsAlgClosed k]
  [Algebra Fq k] [Algebra.IsAlgebraic Fq k] [Field FK] [Algebra k[X] FK] [IsFractionRing k[X] FK]

variable (φ : Pi1 Fq[X] (RatFunc Fq)) (τK : FK ≃+* FK)
  (hs : ∀ c : FK, sigTA1 p Fq k FK φ (algebraMap FK (maxUnram k[X] FK) c) = algebraMap FK (maxUnram k[X] FK) (τK c))

theorem jB_alg (a : Fq[X]) :
    jB p Fq k FK (algebraMap Fq[X] (proChart Fq[X] (RatFunc Fq) Fq[X]) a) =
      algebraMap k[X] (integralClosure k[X] (genS k[X]).Ω) (map (algebraMap Fq k) a) :=
  Subtype.ext (jA1_alg p Fq k FK a)

theorem jB_cmp (g : Gal (genPt k[X])) (b : proChart Fq[X] (RatFunc Fq) Fq[X]) :
    jB p Fq k FK ((cmpA1 p Fq k FK (genToPi1 k[X] FK g) : Pi1 Fq[X] (RatFunc Fq)) • b) =
      galB (conj k[X] g) (jB p Fq k FK b) :=
  Subtype.ext (jA1_cmp p Fq k FK g b)

variable (τA : k[X] ≃+* k[X]) (hτ : ∀ a : k[X], τK (algebraMap k[X] FK a) = algebraMap k[X] FK (τA a))

theorem jB_phi (b : proChart Fq[X] (RatFunc Fq) Fq[X]) :
    jB p Fq k FK (φ • b) = twB τA (tauS k[X] FK (sigTA1 p Fq k FK φ) τK hs)
      (tauS_alg k[X] FK τA (sigTA1 p Fq k FK φ) τK hs hτ) (jB p Fq k FK b) :=
  Subtype.ext (by rw [twB_coe]; exact jA1_phi p Fq k FK φ τK hs b)

end RamanujanPetersson.EtArithB1

end


end


