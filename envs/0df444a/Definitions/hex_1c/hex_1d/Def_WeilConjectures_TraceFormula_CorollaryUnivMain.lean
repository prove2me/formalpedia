-- Prove2me | Definitions.hex_1c.hex_1d.Def_WeilConjectures_TraceFormula_CorollaryUnivMain
-- name    : WeilConjectures_TraceFormula_CorollaryUnivMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T15:41:53.098159+00:00
-- url     : https://prove2.me/theorems/1c1d41e3-555f-5d29-8728-50edccc24467
-- title:
--   Level models in an arbitrary universe
-- statement:
--   Let $\ell$ be a prime, $\nu\ge0$, $N\ge0$, and $L$ a complex of $\mathbb Z/\ell^{\nu+1}$-modules indexed by $\mathbb N$, with terms in an arbitrary universe. A level model of $L$ (`LevelModelU`) is a matrix complex $C$ over $\mathbb Z/\ell^{\nu+1}$, with ranks $r(i)$ vanishing for $i>N$, together with a chain map $u:C\to L$ (linear maps $(\mathbb Z/\ell^{\nu+1})^{r(i)}\to L_i$) that is a quasi-isomorphism.
--
--   Given a level model $P_1=(C_1,u_1)$ of a complex $L_1$ at level $\nu+1$ and semilinear maps $\rho_i:L_{1,i}\to L_i$ over the reduction $\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell^{\nu+1}$, `LevelModelU.ut` is the linear extension $\tilde u:(\mathbb Z/\ell^{\nu+1})^{r_1(i)}\to L_i$ of $\rho_i\circ u_{1,i}$, which compares the reduction of the model at level $\nu+1$ with $L$.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11: models of a perfect complex by bounded complexes of finite free $\mathbb Z/\ell^{\nu+1}$-modules, compatible from one level to the next. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Level models in an arbitrary universe -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u w

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A level model (`LevelModel`) for a complex with terms in `Type w`. -/
structure LevelModelU {ν : ℕ} (L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))) (N : ℕ) where
  r : ℕ → ℕ
  C : MatCx (ZMod (ℓ ^ (ν + 1))) r
  u : ∀ i, (Fin (r i) → ZMod (ℓ ^ (ν + 1))) →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i
  r_eq_zero : ∀ i, N < i → r i = 0
  hu : Cx.IsChain C.toCx L u
  hq : Cx.IsQIso C.toCx L u

variable {ν : ℕ} {L : Cx.{0, w} (ZMod (ℓ ^ (ν + 1)))} {N : ℕ}

variable {L₁ : Cx.{0, w} (ZMod (ℓ ^ (ν + 1 + 1)))}

/-- The extension `ũ : C_{ν+1} ⊗ Λ_ν → L_ν` of `ρ ∘ u_{ν+1}`. -/
abbrev LevelModelU.ut (P₁ : LevelModelU L₁ N) (ρ : ∀ i, L₁.X i →ₛₗ[redZ (ℓ := ℓ) ν] L.X i) :
    ∀ i, (Fin (P₁.r i) → ZMod (ℓ ^ (ν + 1))) →ₗ[ZMod (ℓ ^ (ν + 1))] L.X i :=
  fun i ↦ tildeU (redZ (ℓ := ℓ) ν) (n := P₁.r i) ((ρ i).comp (P₁.u i))

end WeilConjectures.TraceFormula.Univ


