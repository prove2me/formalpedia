-- Prove2me | Definitions.hex_57.hex_46.Def_WeilConjectures_TraceFormula_CorollaryModEllMain
-- name    : WeilConjectures_TraceFormula_CorollaryModEllMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:42:41.428739+00:00
-- url     : https://prove2.me/theorems/5746c64d-a961-5075-b5d6-404cd0d07909
-- title:
--   Cohomological dimension of projective space and Noether normalization, as hypotheses
-- statement:
--   For a prime $\ell$:
--   - `PNCdHyp ℓ`: for every algebraically closed $\Omega$ with $\ell\ne0$ in $\Omega$, every $n$ and every constructible torsion sheaf $G$ on $\mathbb P^n_\Omega$ killed by $\ell$, $H^i(\mathbb P^n_\Omega,G)=0$ for $i>2n$;
--   - `NoetherProjHyp`: every closed $Y\subset\mathbb P^N_\Omega$, smooth of relative dimension $n$ over $\Omega$, admits a finite morphism to $\mathbb P^n_\Omega$ over $\Omega$;
--   - `geomEmb`: the base change to $\bar k$ of a projective embedding $X\to\mathbb P^N_k$.
--
--   These are statements (propositions), proved elsewhere (`pnCdHyp_of'`, `exists_finite_PS`).
--
--   **Formalization Note.** The coefficient sheaf $\Lambda_0=\mathbb Z/\ell$ (`Lam ℓ 0`) is registered as finite.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. I, Theorem 8.8, p. 94 (PDF p. 110): $R^\nu f_*\mathcal F=0$ for $\nu>2\dim X/S$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cohomological dimension of projective space and Noether normalization, as hypotheses -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness WeilConjectures.TraceFormula.Assembly

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

/-- Cohomology of `ℓ`-torsion constructible sheaves on `ℙ^n` vanishes above degree `2n`. -/
def PNCdHyp : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω], (ℓ : Ω) ≠ 0 → ∀ (n : ℕ)
    (G : SmallEtaleAbelianSheaf (PS Ω n)), IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ i : ℕ, 2 * n < i → Subsingleton (G.H i)

/-- Projective smooth varieties of dimension `n` admit a finite map to `ℙ^n` (Noether normalization). -/
def NoetherProjHyp : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (N n : ℕ) (Y : Scheme.{0}) (j : Y ⟶ PS Ω N),
    IsClosedImmersion j → SmoothOfRelativeDimension n (j ≫ ProjSpace.π Ω N) →
      ∃ π : Y ⟶ PS Ω n, IsFinite π ∧ π ≫ ProjSpace.π Ω n = j ≫ ProjSpace.π Ω N

section Const

variable [Fact ℓ.Prime] {Y : Scheme.{0}}

/-- The coefficient group `Λ₀ = ℤ/ℓ` is finite. Registered as an instance. -/
instance instFiniteToTypeAbAddMonoidHomCarrierLamOfNatNat : Finite (ToType (Lam.{0} ℓ 0)) :=
  inferInstanceAs (Finite (ULift (ZMod (ℓ ^ (0 + 1)))))

end Const

section Geom

variable {ℓ} [Fact ℓ.Prime] {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)
  {N : ℕ} {Y : Scheme.{0}} (j : Y ⟶ PS Ω N) [IsClosedImmersion j]

end Geom

section BaseChange

variable {k : Type} [Field k] {X : Scheme.{0}} (f : X ⟶ Spec (.of k))

variable {N : ℕ} (i : X ⟶ PS k N) (hi : i ≫ ProjSpace.π k N = f)

/-- Base change to the algebraic closure of a projective embedding `X ⟶ ℙ^N_k`. -/
abbrev geomEmb : geom f ⟶ PS (AlgebraicClosure k) N :=
  (ProjSpace.isPullback_map k (AlgebraicClosure k) N).lift (pullback.fst f (toBase k) ≫ i)
    (pullback.snd f (toBase k)) (by rw [Category.assoc, hi, pullback.condition]; rfl)

end BaseChange

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) [Fact ℓ.Prime]

end Weil

end WeilConjectures.TraceFormula.ModEll


