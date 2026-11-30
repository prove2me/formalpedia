-- Prove2me | Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:22:15.723575+00:00
-- url     : https://prove2.me/theorems/8399d5f0-ca53-5242-ad56-c95ebd25316f
-- title:
--   Leaf Chart Cut
-- statement:
--   Definitions and structural lemmas for Leaf Chart Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChartCut.lean

import Definitions.hex_fb.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafIndExc
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.RingHom.Locally
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TensorProduct
namespace LateralTheory.CohomologicalPurity.ChartCut
def LocStd (e d : ℕ) {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (I : Ideal A) : Prop :=
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension (e + d)) φ ∧
  RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension e) ((Ideal.Quotient.mk I).comp φ)
def Std (e d : ℕ) {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (I : Ideal A) : Prop :=
  φ.IsStandardSmoothOfRelativeDimension (e + d) ∧ ((Ideal.Quotient.mk I).comp φ).IsStandardSmoothOfRelativeDimension e
def IsCoord {e d : ℕ} {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (I : Ideal A) (x : Fin d → A)
    (y : Fin e → A) : Prop :=
  (MvPolynomial.eval₂Hom φ (Sum.elim x y)).Etale ∧ I = Ideal.span (Set.range x)
def LeafLoc : Prop := ∀ (d : ℕ) (P : SP d) (x : P.X) (W : P.X.Opens), x ∈ W →
  ∃ V : P.X.affineOpens, x ∈ V.1 ∧ V.1 ≤ W ∧
    ∃ (R : Type) (_ : CommRing R) (φ : R →+* Γ(P.X, V.1)), LocStd P.e d φ (P.ι.ker.ideal V)
def LeafShrink : Prop := ∀ (e d : ℕ) (R A : Type) [CommRing R] [CommRing A] (φ : R →+* A) (I p : Ideal A), p.IsPrime → I ≤ p →
  LocStd e d φ I → ∃ f, f ∉ p ∧ ∀ (A' : Type) [CommRing A'] [Algebra A A'] [IsLocalization.Away f A'],
    Std e d ((algebraMap A A').comp φ) (I.map (algebraMap A A'))
def LeafRank : Prop := ∀ (e d : ℕ) (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (I p : Ideal A) [p.IsPrime], I ≤ p →
  Algebra.IsStandardSmoothOfRelativeDimension (e + d) R A → Algebra.IsStandardSmoothOfRelativeDimension e R (A ⧸ I) →
  Module.finrank p.ResidueField (p.ResidueField ⊗[A] I) = d
def LeafPick : Prop := ∀ (d : ℕ) (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M] (p : Ideal A)
  [p.IsPrime], Module.finrank p.ResidueField (p.ResidueField ⊗[A] M) = d →
  ∃ (x : Fin d → M) (f : A), f ∉ p ∧ ∀ m : M, f • m ∈ Submodule.span A (Set.range x)
def LeafSpan : Prop := ∀ (e d : ℕ) (R A : Type) [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
  (I p : Ideal A), p.IsPrime → I ≤ p → Algebra.IsStandardSmoothOfRelativeDimension e R (A ⧸ I) →
  ∀ (x : Fin d → A) (f : A), (∀ j, x j ∈ I) → f ∉ p → (∀ a ∈ I, f * a ∈ Ideal.span (Set.range x)) →
  ∃ (y : Fin e → A) (g : A), g ∉ p ∧ ∀ ω : Ω[A⁄R],
    g • ω ∈ Submodule.span A (Set.range fun k => KaehlerDifferential.D R A (Sum.elim x y k))
def LeafEt : Prop := ∀ (n : ℕ) (R A ι : Type) [CommRing R] [CommRing A] [Algebra R A] [Fintype ι] (z : ι → A),
  Fintype.card ι = n → Algebra.IsStandardSmoothOfRelativeDimension n R A →
  Submodule.span A (Set.range fun k => KaehlerDifferential.D R A (z k)) = ⊤ →
  (MvPolynomial.eval₂Hom (algebraMap R A) z).Etale
def LeafCoord : Prop := ∀ (e d : ℕ) (R A : Type) [CommRing R] [CommRing A] (φ : R →+* A) (I p : Ideal A), p.IsPrime → I ≤ p →
  Std e d φ I → ∃ f, f ∉ p ∧ ∀ (A' : Type) [CommRing A'] [Algebra A A'] [IsLocalization.Away f A'],
    ∃ (x : Fin d → A') (y : Fin e → A'), IsCoord ((algebraMap A A').comp φ) (I.map (algebraMap A A')) x y
def LeafSec : Prop := ∀ (A T : Type) [CommRing A] [CommRing T] (φ : A →+* T) (I : Ideal A) (μ : T →+* A ⧸ I), φ.Etale →
  μ.comp φ = Ideal.Quotient.mk I → ∃ t : T, μ t = 1 ∧ ∀ s : T, μ s = 0 → t * s ∈ I.map φ
def LeafPoly : Prop := ∀ (e d : ℕ) (R A : Type) [CommRing R] [CommRing A] (φ : R →+* A) (I : Ideal A) (x : Fin d → A)
  (y : Fin e → A), IsCoord φ I x y →
  (MvPolynomial.eval₂Hom ((MvPolynomial.C : A ⧸ I →+* MvPolynomial (Fin d) (A ⧸ I)).comp ((Ideal.Quotient.mk I).comp φ))
    (Sum.elim MvPolynomial.X fun i => MvPolynomial.C (Ideal.Quotient.mk I (y i)))).Etale
def LeafNbhd : Prop := ∀ (e d : ℕ) (R A : Type) [CommRing R] [CommRing A] (φ : R →+* A) (I : Ideal A) (x : Fin d → A)
  (y : Fin e → A), IsCoord φ I x y → Chart d A I
end LateralTheory.CohomologicalPurity.ChartCut


