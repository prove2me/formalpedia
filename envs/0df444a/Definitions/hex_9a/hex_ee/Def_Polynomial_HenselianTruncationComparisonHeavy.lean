-- Prove2me | Definitions.hex_9a.hex_ee.Def_Polynomial_HenselianTruncationComparisonHeavy
-- name    : Polynomial_HenselianTruncationComparisonHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:00.667103+00:00
-- url     : https://prove2.me/theorems/9aeec194-df05-5265-a6ee-aca2120b2ff0
-- title:
--   $R\langle t\rangle/(t^{n+1})\cong R[t]/(t^{n+1})$ and its basis
-- statement:
--   For a local ring $R$, $R\langle t\rangle$ (Lean `henselianOrigin R`) is the henselization of the local ring $R[t]_{(\mathfrak m_R,t)}$. For a ring $R$ and $n\in\mathbb N$: $R[t]/(t^{n+1})$ is Lean `truncationRing R n`, $R\langle t\rangle/(t^{n+1})$ is `henselianTruncationRing R n`, $R[t]/(t^n)$ is `polynomialPowerQuotient R n` and $R\langle t\rangle/(t^n)$ is `henselianPowerQuotient R n`; the maps between levels are the projections. For a henselian local ring $R$:
--
--   - `henselianTruncationComparison R n`: a ring isomorphism $R\langle t\rangle/(t^{n+1})\cong R[t]/(t^{n+1})$ sending the class of each $p\in R[t]$ to the class of $p$ (bundled with this property);
--   - `henselianTruncationEquiv R n`: the same isomorphism as an $R$-algebra isomorphism;
--   - `henselianTruncationBasis R n`: the basis of $R\langle t\rangle/(t^{n+1})$ over $R$ indexed by $\{0,\dots,n\}$, transported from $1,t,\dots,t^n$.
--
--   **Formalization Note.** This file uses the separately published statements `Polynomial.truncation_henselianLocalRing` and `WeilConjectures.Etale.localHenselizationSurjectiveEquiv_symm_mk_algebraMap` (imported as statements).
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 156.2 (tag 05WQ), p. 426. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, proof of Theorem 7.7 b) ($H^0(U,\mathcal O)=A\{t\}$, $H^0(V,\mathcal O)=A$, $H^0(U_\nu,\mathcal O)=A\{t\}/t^{\nu+1}A\{t\}$, a free $A$-module), p. 79 (PDF p. 95). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_17.Def_Polynomial_HenselianPolynomialTruncation
import Definitions.hex_39.hex_ff.Def_Polynomial_TruncationLocalizationEquiv
import Theorems.hex_5f.hex_f5.Thm_Polynomial_truncation_henselianLocalRing
import Theorems.hex_2a.hex_8c.Thm_WeilConjectures_Etale_localHenselizationSurjectiveEquiv_symm_mk_algebraMap
import Definitions.hex_71.hex_79.Def_WeilConjectures_Etale_Henselization_HenselianLocalHenselizationEquivHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $R\langle t\rangle/(t^{n+1})\cong R[t]/(t^{n+1})$ and its basis -/

set_option autoImplicit false

noncomputable section

universe u

open IsLocalRing
open WeilConjectures.Etale
open WeilConjectures.Etale.Henselization
open WeilConjectures.Etale.Henselization

namespace Polynomial

/-- The ring isomorphism `R⟨t⟩ ⧸ (t^(n+1)) ≃ R[t] ⧸ (t^(n+1))` with its value on polynomials. -/
def henselianTruncationComparison
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    { e : henselianTruncationRing R n ≃+* truncationRing R n //
      ∀ p : R[X], e (Ideal.Quotient.mk (henselianTruncationIdeal R n)
        (algebraMap R[X] (henselianOrigin R) p)) =
        Ideal.Quotient.mk (truncationIdeal R n) p } := by
  let L := originPolynomialLocalization R
  let H := henselianOrigin R
  let T := truncationRing R n
  let I : Ideal L := (truncationIdeal R n).map (algebraMap R[X] L)
  let E : (L ⧸ I) ≃ₐ[R[X]] T := truncationLocalizationEquiv R n
  letI henselianT : HenselianLocalRing T := Polynomial.truncation_henselianLocalRing R n

  let π : L →+* T := (E : (L ⧸ I) →+* T).comp (Ideal.Quotient.mk I)
  have hπ : Function.Surjective π := E.surjective.comp Ideal.Quotient.mk_surjective
  have hker : RingHom.ker π = I :=
    (RingHom.ker_comp_of_injective (Ideal.Quotient.mk I) (f := (E : (L ⧸ I) →+* T))
      E.injective).trans Ideal.mk_ker

  let c : pairHenselization (maximalIdeal T) ≃+* (H ⧸ (RingHom.ker π).map (algebraMap L H)) :=
    localHenselizationSurjectiveEquiv (L := L) (B := T) π hπ
  let b : pairHenselization (maximalIdeal T) ≃ₐ[T] T := henselianLocalHenselizationEquiv T
  have hJ : (RingHom.ker π).map (algebraMap L H) = henselianTruncationIdeal R n := by
    rw [hker]
    change ((truncationIdeal R n).map (algebraMap R[X] L)).map (algebraMap L H) =
      (truncationIdeal R n).map (algebraMap R[X] H)
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R[X] L H]
  let q : (H ⧸ (RingHom.ker π).map (algebraMap L H)) ≃+* henselianTruncationRing R n :=
    Ideal.quotEquivOfEq hJ
  let cq : pairHenselization (maximalIdeal T) ≃+* henselianTruncationRing R n := c.trans q
  refine ⟨cq.symm.trans b.toRingEquiv, fun p ↦ ?_⟩
  have hpH : algebraMap R[X] H p = algebraMap L H (algebraMap R[X] L p) :=
    IsScalarTower.algebraMap_apply R[X] L H p
  have hq : q.symm (Ideal.Quotient.mk (henselianTruncationIdeal R n)
        (algebraMap R[X] H p)) =
      Ideal.Quotient.mk ((RingHom.ker π).map (algebraMap L H))
        (algebraMap L H (algebraMap R[X] L p)) := by
    change (Ideal.quotEquivOfEq hJ).symm _ = _
    rw [Ideal.quotEquivOfEq_symm, Ideal.quotEquivOfEq_mk, hpH]
  have hc := WeilConjectures.Etale.localHenselizationSurjectiveEquiv_symm_mk_algebraMap (L := L) (B := T) π hπ
    (algebraMap R[X] L p)
  have hb := b.commutes (π (algebraMap R[X] L p))
  rw [Algebra.algebraMap_self_apply] at hb
  change b (c.symm (q.symm (Ideal.Quotient.mk (henselianTruncationIdeal R n)
    (algebraMap R[X] H p)))) = _
  rw [hq, hc, hb]
  change E (Ideal.Quotient.mk I (algebraMap R[X] L p)) =
    Ideal.Quotient.mk (truncationIdeal R n) p
  rw [Ideal.Quotient.mk_algebraMap]
  exact E.commutes p

/-- The `R`-algebra isomorphism `R⟨t⟩ ⧸ (t^(n+1)) ≃ R[t] ⧸ (t^(n+1))`. -/
noncomputable def henselianTruncationEquiv
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    henselianTruncationRing R n ≃ₐ[R] truncationRing R n := by
  let c := henselianTruncationComparison R n
  refine { __ := c.val, commutes' := ?_ }
  intro r
  change c.val (Ideal.Quotient.mk (henselianTruncationIdeal R n)
    (algebraMap R[X] (henselianOrigin R) (C r))) =
      Ideal.Quotient.mk (truncationIdeal R n) (C r)
  exact c.property (C r)

/-- The basis `1, t, …, t^n` of `R⟨t⟩ ⧸ (t^(n+1))` over `R`. -/
noncomputable def henselianTruncationBasis
    (R : Type u) [CommRing R] [HenselianLocalRing R] (n : ℕ) :
    Module.Basis (Fin (n + 1)) R (henselianTruncationRing R n) := by
  let b : Module.Basis (Fin ((X ^ (n + 1) : R[X]).natDegree)) R (truncationRing R n) :=
    (AdjoinRoot.powerBasis' (monic_X.pow (n + 1) : (X ^ (n + 1) : R[X]).Monic)).basis
  let b0 : Module.Basis (Fin (n + 1)) R (truncationRing R n) :=
    b.reindex (finCongr (natDegree_X_pow (R := R) (n + 1)))
  exact b0.map (henselianTruncationEquiv R n).symm.toLinearEquiv

end Polynomial


