-- Prove2me | Definitions.hex_7e.hex_a9.Def_WeilConjectures_TraceFormula_CorollaryModEllPN
-- name    : WeilConjectures_TraceFormula_CorollaryModEllPN
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:41:36.590891+00:00
-- url     : https://prove2.me/theorems/7ea99c89-5af1-5838-8684-97a4cc83543b
-- title:
--   Constructibility and vanishing of higher direct images along a projection, as hypotheses
-- statement:
--   For a prime $\ell$ and $\Omega$ algebraically closed with $\ell\ne0$, writing $p_1:\mathbb P^N_\Omega\times\mathbb P^1_\Omega\to\mathbb P^N_\Omega$:
--   - `RqConstrHyp ℓ`: $R^bp_{1*}F$ is constructible torsion for every constructible torsion $F$ killed by $\ell$;
--   - `RqVanishHyp ℓ`: $R^bp_{1*}F=0$ for $b>2$;
--   - `PNFin ℓ`: $H^i(\mathbb P^N_\Omega,G)$ is finite for constructible torsion $G$ killed by $\ell$;
--   - `nsmul_id_map`: additive functors preserve $\ell\cdot\mathrm{id}=0$.
--
--   **Formalization Note.** Projective space over a field is registered as locally noetherian.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. I, Theorem 8.8, p. 94 (PDF p. 110): $R^\nu f_*\mathcal F=0$ for $\nu>2\dim X/S$. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_18.hex_ac.Def_WeilConjectures_CurveTrace_PerfectFiniteSupport
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray
import Definitions.hex_57.hex_d0.Def_WeilConjectures_TraceFormula_ProjDegShift
import Definitions.hex_80.hex_b5.Def_WeilConjectures_TraceFormula_ProjMuSourceFibre

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Constructibility and vanishing of higher direct images along a projection, as hypotheses -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.ModEll

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (ℓ : ℕ)

/-- Higher direct images along `ℙ^N × ℙ¹ ⟶ ℙ^N` of `ℓ`-torsion constructible sheaves are constructible. -/
def RqConstrHyp : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω], (ℓ : Ω) ≠ 0 → ∀ (N : ℕ)
    (F : SmallEtaleAbelianSheaf (SP Ω N)), IsConstructibleTorsion F → ℓ • 𝟙 F = 0 →
      ∀ b : ℕ, IsConstructibleTorsion ((higherDirectImage (p₁ Ω N) b).obj F)

/-- Higher direct images along `ℙ^N × ℙ¹ ⟶ ℙ^N` vanish above degree 2. -/
def RqVanishHyp : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω], (ℓ : Ω) ≠ 0 → ∀ (N : ℕ)
    (F : SmallEtaleAbelianSheaf (SP Ω N)), IsConstructibleTorsion F → ℓ • 𝟙 F = 0 →
      ∀ b : ℕ, 2 < b → IsZero ((higherDirectImage (p₁ Ω N) b).obj F)

/-- Cohomology of `ℓ`-torsion constructible sheaves on `ℙ^N` is finite. -/
def PNFin : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω], (ℓ : Ω) ≠ 0 → ∀ (N : ℕ)
    (G : SmallEtaleAbelianSheaf (PS Ω N)), IsConstructibleTorsion G → ℓ • 𝟙 G = 0 →
      ∀ i : ℕ, Finite (G.H i)

section Lemmas

variable {ℓ}

lemma nsmul_id_map {Z Z' : Scheme.{0}} (Φ : SmallEtaleAbelianSheaf Z ⥤ SmallEtaleAbelianSheaf Z')
    [Φ.Additive] {A : SmallEtaleAbelianSheaf Z} (hA : ℓ • 𝟙 A = 0) : ℓ • 𝟙 (Φ.obj A) = 0 := by
  rw [← Φ.map_id, ← Functor.map_nsmul, hA, Φ.map_zero]

/-- Projective space over a field is locally noetherian. Registered as an instance. -/
instance isLocallyNoetherian_PS_field (Ω : Type) [Field Ω] (N : ℕ) :
    IsLocallyNoetherian (PS Ω N) :=
  LocallyOfFiniteType.isLocallyNoetherian (ProjSpace.π Ω N)

end Lemmas

section Induction

variable {ℓ} (hrad : RadicialPushforwardHyp.{0}) (hc : RqConstrHyp ℓ) (hv : RqVanishHyp ℓ)
  {Ω : Type} [Field Ω] [IsAlgClosed Ω] (hℓ : (ℓ : Ω) ≠ 0)

end Induction

end WeilConjectures.TraceFormula.ModEll


