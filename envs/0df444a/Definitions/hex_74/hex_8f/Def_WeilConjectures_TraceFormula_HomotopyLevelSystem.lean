-- Prove2me | Definitions.hex_74.hex_8f.Def_WeilConjectures_TraceFormula_HomotopyLevelSystem
-- name    : WeilConjectures_TraceFormula_HomotopyLevelSystem
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T04:01:19.04959+00:00
-- url     : https://prove2.me/theorems/748fd2c2-18f2-428f-a39f-628cec17a673
-- title:
--   Systems of matrix complexes whose endomorphisms reduce to each other up to homotopy, and their strictification
-- statement:
--   Fix a prime $\ell$ and ranks $r$. Matrix complexes, endomorphisms, level systems and perfect models are as in `MatrixComplex`, `LevelSystem` and `PerfectModel`; $\mathrm{red}_\nu:\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell^{\nu+1}$ is reduction.
--
--   - For a matrix complex $C$ and $s^i\in M_{r_i\times r_{i+1}}(R)$, the correction $h(s)^0=s^0d^0$, $h(s)^{i+1}=d^is^i+s^{i+1}d^{i+1}$ is an endomorphism of $C$; adding it to an endomorphism gives an endomorphism inducing **the same map on cohomology**.
--   - A **homotopy system** consists of matrix complexes $C_\nu$ over $\mathbb Z/\ell^{\nu+1}$ whose differentials reduce to each other ($\mathrm{red}_\nu(d_{C_{\nu+1}})=d_{C_\nu}$), endomorphisms $\varphi_\nu$ of $C_\nu$, and matrices $\sigma_\nu$ with
--   $$\mathrm{red}_\nu(\varphi_{\nu+1})=\varphi_\nu+h(\sigma_\nu),$$
--   i.e. the endomorphisms reduce to each other only up to an explicit homotopy.
--   - **Strictification.** Lifting the homotopies step by step (entries lifted along the surjection $\mathbb Z/\ell^{\nu+2}\to\mathbb Z/\ell^{\nu+1}$) gives endomorphisms $\psi_\nu=\varphi_\nu+h(k_\nu)$ that reduce to each other exactly, hence a level system with the same complexes, whose endomorphisms induce the same maps on cohomology as the $\varphi_\nu$.
--   - A **homotopy model** of the cohomology of a scheme $X$ with endomorphism $g$ in degrees $\le N$ is a perfect model in which the level system is replaced by a homotopy system: ranks vanishing above $N$ and additive isomorphisms $H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})\cong H^i(C_\nu)$ compatible with reductions and transporting $g^*$ to $H^i(\varphi_\nu)$. Strictification turns a homotopy model into a perfect model with the same complexes and isomorphisms; conversely every perfect model is a homotopy model (with zero homotopies).
--   - `HtpyModelHyp p ℓ` is the **predicate** asserting that for every finite field $k$ of characteristic $p$, every $n$ and every smooth, geometrically irreducible, projective $X/k$ of relative dimension $n$, with $\ell\neq p$, the base change $X_{\bar k}$ with its geometric Frobenius has a homotopy model in degrees $\le 2n$. It is a definition; it is not proved here.
--
--   **Formalization Note.** Schemes of a homotopy model live in universe $u$; in `HtpyModelHyp` they live in universe $0$, $k$ in `Type`. The lift of entries uses `Function.surjInv`, a choice. The geometric base change and Frobenius are `geom` and `geomFrob` of `BaseChange`.
-- source:
--   P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.13, pp. 97–98: the endomorphisms of the perfect complexes $K_n$ are realized, via SGA 5 XV 3.3, by endomorphisms of complexes that reduce to each other; the step-by-step correction of homotopies is an auxiliary construction of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Systems of matrix complexes whose endomorphisms reduce to each other up to homotopy, and their strictification -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Assembly

open WeilConjectures.Etale WeilConjectures.TraceFormula

universe u

section Htpy

variable {R : Type*} [CommRing R] {r : ℕ → ℕ}

/-- The correction `s ↦ (s 0 * C.d 0, C.d i * s i + s (i + 1) * C.d (i + 1))`: the endomorphism of `C` given by a homotopy `s`. -/
def htpy (C : MatCx R r) (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) :
    ∀ i, Matrix (Fin (r i)) (Fin (r i)) R
  | 0 => s 0 * C.d 0
  | i + 1 => C.d i * s i + s (i + 1) * C.d (i + 1)

variable {C : MatCx R r}

lemma htpy_zero' : htpy C (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext i
  cases i <;> simp [htpy]

lemma htpy_add (s t : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (i : ℕ) :
    htpy C (fun j ↦ s j + t j) i = htpy C s i + htpy C t i := by
  cases i with
  | zero => simp [htpy, Matrix.add_mul]
  | succ i => simp only [htpy, Matrix.add_mul, Matrix.mul_add]; abel

lemma htpy_neg (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (i : ℕ) :
    htpy C (fun j ↦ - s j) i = - htpy C s i := by
  cases i with
  | zero => simp [htpy]
  | succ i => simp only [htpy, Matrix.neg_mul, Matrix.mul_neg]; abel

lemma htpy_sub (s t : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (i : ℕ) :
    htpy C (fun j ↦ s j - t j) i = htpy C s i - htpy C t i := by
  simp only [sub_eq_add_neg]
  rw [htpy_add, htpy_neg]

lemma d_d_mul (i : ℕ) {n : Type*} [Fintype n] (M : Matrix (Fin (r i)) n R) :
    C.d (i + 1) * (C.d i * M) = 0 := by
  rw [← Matrix.mul_assoc, C.d_d, Matrix.zero_mul]

lemma htpy_isEndo (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) : C.IsEndo (htpy C s) := by
  intro i
  cases i with
  | zero =>
    simp only [htpy, Matrix.add_mul, Matrix.mul_assoc, C.d_d, Matrix.mul_zero, add_zero]
  | succ i =>
    simp only [htpy, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, d_d_mul, C.d_d,
      Matrix.mul_zero, add_zero, zero_add]

lemma IsEndo.add' {φ ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ)
    (hψ : C.IsEndo ψ) : C.IsEndo fun i ↦ φ i + ψ i := fun i ↦ by
  rw [Matrix.add_mul, Matrix.mul_add, hφ i, hψ i]

lemma IsEndo.of_eq_add_htpy {φ ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ)
    (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) (h : ∀ i, ψ i = φ i + htpy C s i) :
    C.IsEndo ψ := by
  have : ψ = fun i ↦ φ i + htpy C s i := funext h
  rw [this]
  exact IsEndo.add' hφ (htpy_isEndo s)

lemma Hendo_eq_of_htpy {φ ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R} (hφ : C.IsEndo φ)
    (hψ : C.IsEndo ψ) (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R)
    (h : ∀ i, ψ i = φ i + htpy C s i) (i : ℕ) : MatCx.Hendo hψ i = MatCx.Hendo hφ i := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z ↦ ?_)
  change C.cls (MatCx.cycEndo hψ i z) = C.cls (MatCx.cycEndo hφ i z)
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, C.cls_eq_zero_iff]
  have hz : C.d i *ᵥ (z : Fin (r i) → R) = 0 := z.2
  have hv : ((MatCx.cycEndo hψ i z - MatCx.cycEndo hφ i z : C.cyc i) : Fin (r i) → R) =
      htpy C s i *ᵥ (z : Fin (r i) → R) := by
    change ψ i *ᵥ (z : Fin (r i) → R) - φ i *ᵥ (z : Fin (r i) → R) = _
    rw [h i, Matrix.add_mulVec, add_sub_cancel_left]
  rw [hv]
  cases i with
  | zero =>
    rw [MatCx.bd_zero, Submodule.mem_bot]
    change (s 0 * C.d 0) *ᵥ _ = 0
    rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  | succ i =>
    refine ⟨s i *ᵥ (z : Fin (r (i + 1)) → R), ?_⟩
    change C.d i *ᵥ (s i *ᵥ _) = (C.d i * s i + s (i + 1) * C.d (i + 1)) *ᵥ _
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz,
      Matrix.mulVec_zero, add_zero]

end Htpy

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ → ℕ}

/-- A system of matrix complexes `C ν` over `ZMod (ℓ ^ (ν + 1))` with differentials compatible under reduction, and endomorphisms `φ ν` that reduce to each other up to the homotopies `σ ν`. -/
structure HtpySystem (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ → ℕ) where

  C : ∀ ν, MatCx (ZMod (ℓ ^ (ν + 1))) r

  red : ∀ ν i, ((C (ν + 1)).d i).map (redZ ν) = (C ν).d i

  φ : ∀ ν i, Matrix (Fin (r i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1)))
  φ_endo : ∀ ν, (C ν).IsEndo (φ ν)

  σ : ∀ ν i, Matrix (Fin (r i)) (Fin (r (i + 1))) (ZMod (ℓ ^ (ν + 1)))
  φ_red : ∀ ν i, (φ (ν + 1) i).map (redZ ν) = φ ν i + htpy (C ν) (σ ν) i

namespace HtpySystem

variable (S : HtpySystem ℓ r)

omit [Fact ℓ.Prime] in

/-- A matrix over `ZMod (ℓ ^ (ν + 1 + 1))` reducing to the given matrix over `ZMod (ℓ ^ (ν + 1))`, chosen entrywise. -/
def liftMat (ν : ℕ) {m n : Type*} (M : Matrix m n (ZMod (ℓ ^ (ν + 1)))) :
    Matrix m n (ZMod (ℓ ^ (ν + 1 + 1))) :=
  M.map (Function.surjInv (ZMod.ringHom_surjective (redZ (ℓ := ℓ) ν)))

omit [Fact ℓ.Prime] in
lemma liftMat_map (ν : ℕ) {m n : Type*} (M : Matrix m n (ZMod (ℓ ^ (ν + 1)))) :
    (liftMat ν M).map (redZ ν) = M :=
  Matrix.ext fun _ _ ↦ Function.surjInv_eq (ZMod.ringHom_surjective (redZ (ℓ := ℓ) ν)) _

lemma htpy_map (ν : ℕ) (t : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) (ZMod (ℓ ^ (ν + 1 + 1))))
    (i : ℕ) : (htpy (S.C (ν + 1)) t i).map (redZ ν) =
      htpy (S.C ν) (fun j ↦ (t j).map (redZ ν)) i := by
  cases i with
  | zero => simp only [htpy, Matrix.map_mul, S.red]
  | succ i =>
    simp only [htpy]
    rw [Matrix.map_add _ (map_add (redZ ν)), Matrix.map_mul, Matrix.map_mul, S.red, S.red]

/-- Data at level `ν` of the strictification: an endomorphism `ψ` equal to `φ ν` plus the correction of a homotopy `k`. -/
structure Step (ν : ℕ) where

  ψ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1)))

  k : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) (ZMod (ℓ ^ (ν + 1)))
  hψ : ∀ i, ψ i = S.φ ν i + htpy (S.C ν) k i

/-- The strictification, defined by induction on `ν` by lifting and correcting the homotopies. -/
def step : ∀ ν, S.Step ν
  | 0 => ⟨S.φ 0, fun _ ↦ 0, fun i ↦ by rw [htpy_zero', add_zero]⟩
  | ν + 1 =>
    let t := fun j ↦ liftMat ν (S.σ ν j - (step ν).k j)
    ⟨fun i ↦ S.φ (ν + 1) i - htpy (S.C (ν + 1)) t i, fun j ↦ - t j, fun i ↦ by
      rw [htpy_neg, sub_eq_add_neg]⟩

lemma step_succ_ψ (ν i : ℕ) : (S.step (ν + 1)).ψ i =
    S.φ (ν + 1) i - htpy (S.C (ν + 1)) (fun j ↦ liftMat ν (S.σ ν j - (S.step ν).k j)) i := rfl

lemma step_endo (ν : ℕ) : (S.C ν).IsEndo (S.step ν).ψ :=
  IsEndo.of_eq_add_htpy (S.φ_endo ν) _ (S.step ν).hψ

lemma step_red (ν i : ℕ) : ((S.step (ν + 1)).ψ i).map (redZ ν) = (S.step ν).ψ i := by
  rw [step_succ_ψ, Matrix.map_sub _ (map_sub (redZ ν)), S.φ_red, htpy_map]
  simp only [liftMat_map]
  rw [htpy_sub, (S.step ν).hψ]
  abel

/-- The level system with the same complexes and the strictified endomorphisms. -/
def strictify : LevelSystem ℓ r where
  C := S.C
  red := S.red
  φ ν := (S.step ν).ψ
  φ_endo := S.step_endo
  φ_red := S.step_red

lemma Hendo_strictify (ν i : ℕ) :
    MatCx.Hendo (S.strictify.φ_endo ν) i = MatCx.Hendo (S.φ_endo ν) i :=
  Hendo_eq_of_htpy (S.φ_endo ν) (S.step_endo ν) (S.step ν).k (S.step ν).hψ i

end HtpySystem

/-- A model of the groups `Hfin ℓ X ν i` by a homotopy system of ranks vanishing above `N`, compatibly with reductions and with `g`. -/
structure HtpyModel (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (g : X ⟶ X) (N : ℕ) where

  r : ℕ → ℕ
  r_eq_zero : ∀ i, N < i → r i = 0

  S : HtpySystem ℓ r

  e : ∀ ν i, Hfin ℓ X ν i ≃+ (S.C ν).H i
  e_red : ∀ ν i (x : Hfin ℓ X (ν + 1) i),
    e ν i (redH ℓ X ν i x) = MatCx.Hmap (S.red ν) i (e (ν + 1) i x)
  e_frob : ∀ ν i (x : Hfin ℓ X ν i),
    e ν i (pullbackFin ℓ g ν i x) = MatCx.Hendo (S.φ_endo ν) i (e ν i x)

namespace HtpyModel

variable {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : HtpyModel ℓ X g N)

/-- The perfect model obtained from a homotopy model by strictification. -/
def toPerfectModel : PerfectModel ℓ X g N where
  r := M.r
  r_eq_zero := M.r_eq_zero
  S := M.S.strictify
  e := M.e
  e_red := M.e_red
  e_frob ν i x :=
    (M.e_frob ν i x).trans (LinearMap.congr_fun (M.S.Hendo_strictify ν i) (M.e ν i x)).symm

end HtpyModel

/-- A perfect model viewed as a homotopy model, with zero homotopies. -/
def htpyModelOfPerfect {X : Scheme.{u}} {g : X ⟶ X} {N : ℕ} (M : PerfectModel ℓ X g N) :
    HtpyModel ℓ X g N where
  r := M.r
  r_eq_zero := M.r_eq_zero
  S :=
    { C := M.S.C
      red := M.S.red
      φ := M.S.φ
      φ_endo := M.S.φ_endo
      σ := fun _ _ ↦ 0
      φ_red := fun ν i ↦ by
        rw [M.S.φ_red, show (fun _ ↦ (0 : Matrix _ _ _)) = (fun _ ↦ 0 : ∀ j,
          Matrix (Fin (M.r j)) (Fin (M.r (j + 1))) (ZMod (ℓ ^ (ν + 1)))) from rfl, htpy_zero',
          add_zero] }
  e := M.e
  e_red := M.e_red
  e_frob := M.e_frob

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The predicate: every smooth, geometrically irreducible, projective variety of dimension `n` over a finite field of characteristic `p` has, after base change to an algebraic closure and with its geometric Frobenius, a homotopy model in degrees `≤ 2 n` for `ℓ ≠ p`. -/
def HtpyModelHyp : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (n : ℕ) (X : Scheme.{0})
    (f : X ⟶ Spec (.of k)), SmoothOfRelativeDimension n f → GeometricallyIrreducible f →
    IsProjectiveOver k f → ℓ ≠ p → Nonempty (HtpyModel ℓ (geom f) (geomFrob p f) (2 * n))

end Weil

end WeilConjectures.TraceFormula.Assembly


