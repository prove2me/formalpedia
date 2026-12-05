-- Prove2me | Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
-- name    : WeilConjectures_TraceFormula_PerfectModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:38:57.090803+00:00
-- url     : https://prove2.me/theorems/d738677c-4ac8-520e-91a7-64d36b000dfd
-- title:
--   Perfect models of $H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})$ by strict systems of matrix complexes
-- statement:
--   Let $\ell$ be a prime, $X$ a scheme, $g\colon X\to X$ an endomorphism and $N\ge 0$. Write $H^i_\nu=H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})$, with the reduction maps $H^i_{\nu+1}\to H^i_\nu$ and the pullbacks $g^*$ (see `WeilConjectures_Etale_Coefficients`).
--
--   A **perfect model** of the cohomology of $X$ in degrees $\le N$, with the action of $g$, consists of:
--
--   * ranks $r_i\in\mathbb N$ with $r_i=0$ for $i>N$;
--   * a level system $(C_\nu,\varphi_\nu)_\nu$ of ranks $r$ (see `WeilConjectures_TraceFormula_LevelSystem`);
--   * additive isomorphisms, for all $\nu\ge 0$ and all $i\ge 0$,
--   $$e_{\nu,i}\colon H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})\ \xrightarrow{\ \sim\ }\ H^i(C_\nu)$$
--   which are compatible with the reduction maps on both sides and which transport $g^*$ to $H^i(\varphi_\nu)$.
--
--   Since $r_i=0$ for $i>N$, the existence of a perfect model forces $H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})=0$ for all $i>N$.
--
--   For a perfect model, with $C$ the limit complex over $\mathbb Z_\ell$, the isomorphisms $e_{\nu,i}$ assemble into a $\mathbb Z_\ell$-linear isomorphism $H^i(X,\mathbb Z_\ell)\cong H^i(C)$ and a $\mathbb Q_\ell$-linear isomorphism
--   $$H^i(X,\mathbb Q_\ell)\ \cong\ H^i(C\otimes\mathbb Q_\ell).$$
--
--   A perfect model expresses that the complexes $R\Gamma(X,\mathbb Z/\ell^{\nu+1})$ are perfect and form a strict projective system, compatibly with the endomorphism induced by $g$. It is the hypothesis under which finiteness, traces and duality pass from torsion coefficients to $\mathbb Q_\ell$.
--
--   **Formalization Note.** A perfect model is a structure carrying data (the ranks, the matrices and the isomorphisms $e_{\nu,i}$); the file does not assert that one exists.
--
--   Two hypotheses are stated with this structure, for a prime $p$ and a prime $\ell$.
--
--   - **Existence of perfect models.** For every finite field $k$ of characteristic $p$, every $n$ and every smooth, geometrically irreducible, projective $k$-scheme $X$ of relative dimension $n$, if $\ell\ne p$ then the base change of $X$ to an algebraic closure, with its geometric Frobenius, admits a perfect model in degrees $\le 2n$.
--   - **Trace identity for a model.** Let $X$ be any scheme over a finite field $k$ of characteristic $p$ (no smoothness or projectivity is assumed here) and $M$ a perfect model in degrees $\le 2n$ of its base change to an algebraic closure, with the geometric Frobenius: for all $m\ge1$ and all levels $\nu$, $\#X(k_m)\equiv\sum_{i=0}^{2n}(-1)^i\operatorname{tr}\big((\varphi_{\nu,i})^m\big)\pmod{\ell^{\nu+1}}$, where $k_m$ is the extension of degree $m$ and $\varphi_{\nu,i}$ the matrices of the model at the level of chains (not the induced maps on cohomology).
--
--   Both are propositions used as hypotheses; neither is asserted here.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.11, pp. 96–97, and 4.13, pp. 98–99; E. Freitag, R. Kiehl, Étale Cohomology and the Weil Conjecture, Ergebnisse der Mathematik (3) 13, Springer, 1988, Chapter II, §4, Lemma 4.1 and its proof, pp. 170–171, which rests on Chapter I, §12, Lemma 12.5, pp. 121–122, and Theorem 12.15, p. 128. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Perfect models of $H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})$ by strict systems of matrix complexes -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula

open WeilConjectures.Etale

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A perfect model of the groups `Hfin ℓ X ν i`: a level system of ranks vanishing above `N` whose cohomology is identified with them for all `ν` and `i`, compatibly with reductions and with `g`. -/
structure PerfectModel (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (g : X ⟶ X) (N : ℕ) where

  r : ℕ → ℕ
  r_eq_zero : ∀ i, N < i → r i = 0

  S : LevelSystem ℓ r

  e : ∀ ν i, Hfin ℓ X ν i ≃+ (S.C ν).H i
  e_red : ∀ ν i (x : Hfin ℓ X (ν + 1) i),
    e ν i (redH ℓ X ν i x) = S.redLevel ν i (e (ν + 1) i x)
  e_frob : ∀ ν i (x : Hfin ℓ X ν i),
    e ν i (pullbackFin ℓ g ν i x) = MatCx.Hendo (S.φ_endo ν) i (e ν i x)

namespace PerfectModel

variable {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : PerfectModel ℓ X g N)

/-- The identification of `Hint ℓ X i` with the compatible families of cohomology classes of the model. -/
def hintLimEquiv (i : ℕ) : Hint ℓ X i ≃+ M.S.limH i where
  toFun x := ⟨fun ν ↦ M.e ν i (x.1 ν), fun ν ↦ by
    rw [← M.e_red, x.2 ν]⟩
  invFun y := ⟨fun ν ↦ (M.e ν i).symm (y.1 ν), fun ν ↦ by
    apply (M.e ν i).injective
    rw [M.e_red, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact y.2 ν⟩
  left_inv x := Subtype.ext (funext fun ν ↦ (M.e ν i).symm_apply_apply _)
  right_inv y := Subtype.ext (funext fun ν ↦ (M.e ν i).apply_symm_apply _)
  map_add' x y := Subtype.ext (funext fun ν ↦ map_add (M.e ν i) _ _)

lemma hintLimEquiv_apply (i ν : ℕ) (x : Hint ℓ X i) :
    (M.hintLimEquiv i x).1 ν = M.e ν i (x.1 ν) := rfl

/-- The identification of the cohomology of the limit complex with the compatible families of cohomology classes. -/
def limEquiv (i : ℕ) : M.S.Cz.H i ≃+ M.S.limH i :=
  AddEquiv.ofBijective (M.S.toLim i) (M.S.toLim_bijective i)

/-- The additive identification of `Hint ℓ X i` with the cohomology of the limit complex over `ℤ_[ℓ]`. -/
def hintAddEquiv (i : ℕ) : Hint ℓ X i ≃+ M.S.Cz.H i :=
  (M.hintLimEquiv i).trans (M.limEquiv i).symm

lemma toLim_hintAddEquiv (i : ℕ) (x : Hint ℓ X i) :
    M.S.toLim i (M.hintAddEquiv i x) = M.hintLimEquiv i x :=
  (M.limEquiv i).apply_symm_apply _

lemma e_smul (ν i : ℕ) (c : ZMod (ℓ ^ (ν + 1))) (y : Hfin ℓ X ν i) :
    M.e ν i (c • y) = c • M.e ν i y := by
  have h := map_zmod_smul (dvd_refl _) (M.e ν i).toAddMonoidHom c y
  rw [ZMod.castHom_self] at h
  exact h

/-- The `ℤ_[ℓ]`-linear identification of `Hint ℓ X i` with the cohomology of the limit complex over `ℤ_[ℓ]`. -/
def hintEquiv (i : ℕ) : Hint ℓ X i ≃ₗ[ℤ_[ℓ]] M.S.Cz.H i where
  __ := M.hintAddEquiv i
  map_smul' a x := by
    apply M.S.toLim_injective i
    refine Subtype.ext (funext fun ν ↦ ?_)
    change (M.S.toLim i (M.hintAddEquiv i (a • x))).1 ν =
      (M.S.toLim i (a • M.hintAddEquiv i x)).1 ν
    rw [toLim_hintAddEquiv, hintLimEquiv_apply, LevelSystem.toLim_apply, LinearMap.map_smulₛₗ,
      ← LevelSystem.toLim_apply, toLim_hintAddEquiv, hintLimEquiv_apply]
    change M.e ν i ((PadicInt.toZModPow (ν + 1) a) • x.1 ν) = _
    rw [e_smul]

/-- The `ℚ_[ℓ]`-linear identification of `Hrat ℓ X i` with the cohomology of the limit complex over `ℚ_[ℓ]`. -/
def hratEquiv (i : ℕ) : Hrat ℓ X i ≃ₗ[ℚ_[ℓ]] M.S.Cq.H i :=
  (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ (M.hintEquiv i)).trans (M.S.ratEquiv i)

end PerfectModel

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Hypothesis: every smooth, geometrically irreducible, projective scheme over a finite field of characteristic `p ≠ ℓ` admits, after base change to an algebraic closure and with its geometric Frobenius, a perfect model in degrees at most twice its dimension. -/
def PerfectModelHyp : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (n : ℕ) (X : Scheme.{0})
    (f : X ⟶ Spec (.of k)), SmoothOfRelativeDimension n f → GeometricallyIrreducible f →
    IsProjectiveOver k f → ℓ ≠ p → Nonempty (PerfectModel ℓ (geom f) (geomFrob p f) (2 * n))

/-- Hypothesis: for a perfect model `M`, the number of points over the extension of degree `m` equals, modulo `ℓ ^ (ν + 1)`, the alternating sum of the traces of the `m`-th powers of the Frobenius matrices of `M` at level `ν`. -/
def GlueTraceHyp {n : ℕ} (M : PerfectModel ℓ (geom f) (geomFrob p f) (2 * n)) : Prop :=
  ∀ m, 1 ≤ m → ∀ ν, ((pointCount p f m : ℕ) : ZMod (ℓ ^ (ν + 1))) =
    ∑ i ∈ Finset.range (2 * n + 1), (-1) ^ i * Matrix.trace (M.S.φ ν i ^ m)

end Weil

end WeilConjectures.TraceFormula


