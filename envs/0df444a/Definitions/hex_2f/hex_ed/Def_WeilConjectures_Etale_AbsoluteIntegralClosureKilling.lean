-- Prove2me | Definitions.hex_2f.hex_ed.Def_WeilConjectures_Etale_AbsoluteIntegralClosureKilling
-- name    : WeilConjectures_Etale_AbsoluteIntegralClosureKilling
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:25.857592+00:00
-- url     : https://prove2.me/theorems/2fedc79b-b660-505a-8d19-ca7233079f0e
-- title:
--   Absolute integral closures and the integral-limit killing property
-- statement:
--   For a domain $B$ (universe $u$):
--   - `OmegaB B`: an algebraic closure of the fraction field of $B$; it is algebraic over $B$ (instance).
--   - `absIntClosure B`: the integral closure $\bar B$ of $B$ in `OmegaB B`; `OmegaB B` is its fraction field and it is integrally closed (instances).
--   - `wMap B J T`: for an ideal $J$ and a $B$-algebra $T$, the morphism $\operatorname{Spec}(B/J\otimes_BT)\to\operatorname{Spec}B/J$.
--   - `IntegralLimitKill`: for every domain $B$, ideal $J$, finite abelian group $M$ and class $\eta\in H^{n+1}((\operatorname{Spec}B/J)_{ét},M)$, the pullback of $\eta$ along `wMap B J (absIntClosure B)` vanishes. This is a hypothesis, not asserted here.
--   - $B/J\otimes_BR$ receives $R$ surjectively (`surjective_includeRight`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 82.7 (tag 09ZI, Gabber): for a henselian pair $(A,I)$ and a torsion sheaf $F$, $H^q(\operatorname{Spec}A,F)=H^q(\operatorname{Spec}A/I,F|_Z)$, p. 151. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_6b.Def_WeilConjectures_Etale_QuotientDomainVanishing
import Definitions.hex_55.hex_46.Def_WeilConjectures_Etale_TorsionClassKilling

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Absolute integral closures and the integral-limit killing property -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale TensorProduct

namespace WeilConjectures.Etale.B7

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

section AbsInt

variable (B : Type u) [CommRing B] [IsDomain B]

/-- An algebraic closure of the fraction field of `B`. -/
abbrev OmegaB : Type u := AlgebraicClosure (FractionRing B)

/-- The integral closure of `B` in an algebraic closure of its fraction field. -/
abbrev absIntClosure : Type u := integralClosure B (OmegaB B)

lemma injective_algebraMap_omega : Function.Injective (algebraMap B (OmegaB B)) := by
  rw [IsScalarTower.algebraMap_eq B (FractionRing B) (OmegaB B)]
  exact (algebraMap (FractionRing B) (OmegaB B)).injective.comp (IsFractionRing.injective B _)

/-- The algebraic closure of the fraction field is algebraic over `B`. Registered as an instance. -/
instance instIsAlgebraicOmegaB : Algebra.IsAlgebraic B (OmegaB B) := by
  have : Algebra.IsAlgebraic B (FractionRing B) := IsLocalization.isAlgebraic _ (nonZeroDivisors B)
  exact Algebra.IsAlgebraic.trans B (FractionRing B) (OmegaB B)

/-- The algebraic closure is a fraction field of the absolute integral closure. Registered as an instance. -/
instance instIsFractionRingAbsIntClosureOmegaB : IsFractionRing (absIntClosure B) (OmegaB B) :=
  integralClosure.isFractionRing_of_algebraic (A := B) (L := OmegaB B) fun _x hx ↦
    injective_algebraMap_omega B (hx.trans (map_zero _).symm)

/-- The absolute integral closure is integrally closed. Registered as an instance. -/
instance instIsIntegrallyClosedAbsIntClosure : IsIntegrallyClosed (absIntClosure B) :=
  (IsIntegrallyClosed.integralClosure_eq_bot_iff (OmegaB B)).mp integralClosure_idem

end AbsInt

/-- The morphism `Spec (B/J ⊗_B T) → Spec (B/J)`. -/
abbrev wMap (B : Type u) [CommRing B] (J : Ideal B) (T : Type u) [CommRing T] [Algebra B T] :
    Torsor.SpecR ((B ⧸ J) ⊗[B] T) ⟶ Torsor.SpecR (B ⧸ J) :=
  Spec.map (CommRingCat.ofHom (algebraMap (B ⧸ J) ((B ⧸ J) ⊗[B] T)))

/-- Positive-degree classes with finite constant coefficients on `Spec B/J` die after base change to the absolute integral closure. -/
def IntegralLimitKill : Prop :=
  ∀ (B : Type u) [CommRing B] [IsDomain B] (J : Ideal B) (M : Ab.{u + 1}) [Finite (ToType M)]
    (n : ℕ) (η : Ext (freeSheaf (smallEtaleSiteTopology (Torsor.SpecR (B ⧸ J)))
      (topEtale (Torsor.SpecR (B ⧸ J)))) (const (Torsor.SpecR (B ⧸ J)) M) (n + 1)),
    η.mapExactFunctor (smallEtalePullback (wMap B J (absIntClosure B))) = 0 →
      ∃ T : Subalgebra B (absIntClosure B), Module.Finite B T ∧
        η.mapExactFunctor (smallEtalePullback (wMap B J T)) = 0

lemma surjective_includeRight (B R : Type u) [CommRing B] [CommRing R] [Algebra B R]
    (J : Ideal B) :
    Function.Surjective (Algebra.TensorProduct.includeRight (R := B) (A := B ⧸ J) (B := R)) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a r =>
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨b • r, ?_⟩
    rw [Algebra.TensorProduct.includeRight_apply, ← TensorProduct.smul_tmul, Algebra.smul_def,
      mul_one]
    rfl
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩

end WeilConjectures.Etale.B7


