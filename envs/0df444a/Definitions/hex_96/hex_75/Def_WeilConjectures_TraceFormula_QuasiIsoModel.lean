-- Prove2me | Definitions.hex_96.hex_75.Def_WeilConjectures_TraceFormula_QuasiIsoModel
-- name    : WeilConjectures_TraceFormula_QuasiIsoModel
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T15:29:08.772323+00:00
-- url     : https://prove2.me/theorems/9675d36b-36e9-4009-901a-807dfc89317b
-- title:
--   Models of the cohomology of a scheme by systems of complexes compatible up to homotopy equivalence, and their rectification into homotopy models
-- statement:
--   Fix a prime $\ell$, a scheme $X$ with an endomorphism $g$, and $N$. Quasi-isomorphism systems, rectifications, homotopy systems and homotopy models are as in `MinimalModelRectification` and `HomotopyLevelSystem`; $H^i_\nu=H^i(X_{\mathrm{et}},\mathbb Z/\ell^{\nu+1})$ (`Hfin`).
--
--   - A **quasi-isomorphism model** of the cohomology of $X$ with $g$ in degrees $\le N$ is a quasi-isomorphism system $(C_\nu,\varphi_\nu)$ in degrees $\le N$ with additive isomorphisms $e_\nu:H^i_\nu\cong H^i(C_\nu)$ such that reduction $H^i_{\nu+1}\to H^i_\nu$ corresponds to the map induced by the given homotopy equivalence $\mathrm{red}_\nu(C_{\nu+1})\simeq C_\nu$ after reduction of coefficients, and $g^*$ corresponds to $H^i(\varphi_\nu)$.
--   - **From quasi-isomorphism models to homotopy models.** Given a rectification of the system, transporting the $e_\nu$ along the induced isomorphisms on cohomology gives a homotopy model: compatibility with reductions and with $g^*$ holds exactly on cohomology because homotopic maps induce the same map.
--   - **Conversely**, a homotopy system is a quasi-isomorphism system (identity equivalences, homotopies given by the $\sigma_\nu$ with a sign), and every homotopy model is a quasi-isomorphism model.
--   - `QuasiIsoModelHyp p ℓ` is the **predicate** asserting that for every finite field $k$ of characteristic $p$, every $n$ and every smooth, geometrically irreducible, projective $X/k$ of relative dimension $n$, with $\ell\neq p$, the base change $X_{\bar k}$ with its geometric Frobenius has a quasi-isomorphism model in degrees $\le 2n$. It is a definition; it is not proved here.
--
--   **Formalization Note.** Schemes of a model live in universe $u$; in `QuasiIsoModelHyp` they live in universe $0$, $k$ in `Type`. The geometric base change and Frobenius are `geom` and `geomFrob` of `BaseChange`.
-- source:
--   Auxiliary construction of this formalization; it serves P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.13, pp. 97–98, where the complexes $K_n$ and the endomorphisms $F^*$ are realized at the level of complexes, compatibly with reduction. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_74.hex_8f.Def_WeilConjectures_TraceFormula_HomotopyLevelSystem
import Definitions.hex_14.hex_04.Def_WeilConjectures_TraceFormula_LevelSystem
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_a9.hex_61.Def_WeilConjectures_TraceFormula_MatrixComplexHomotopy
import Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Models of the cohomology of a scheme by systems of complexes compatible up to homotopy equivalence, and their rectification into homotopy models -/

noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Assembly

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime] {N : ℕ}

/-- A model of the groups `Hfin ℓ X ν i` by a quasi-isomorphism system in degrees `≤ N`, compatibly with reductions and with `g`. -/
structure QuasiIsoModel (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (g : X ⟶ X) (N : ℕ) where

  Q : QuasiIsoSystem ℓ N

  e : ∀ ν i, Hfin ℓ X ν i ≃+ (Q.C ν).H i
  e_red : ∀ ν i (x : Hfin ℓ X (ν + 1) i),
    e ν i (redH ℓ X ν i x) = Hhom (Q.cmp ν).hf i
      (MatCx.Hmap (C := Q.C (ν + 1)) (C' := (Q.C (ν + 1)).map (redZ ν)) (f := redZ ν)
        (fun _ ↦ rfl) i (e (ν + 1) i x))
  e_frob : ∀ ν i (x : Hfin ℓ X ν i),
    e ν i (pullbackFin ℓ g ν i x) = MatCx.Hendo (Q.φ_endo ν) i (e ν i x)

namespace QuasiIsoModel

variable {X : Scheme.{u}} {g : X ⟶ X} (M : QuasiIsoModel ℓ X g N) (Rc : Rectified M.Q)

lemma e_red_strict (ν i : ℕ) (x : Hfin ℓ X (ν + 1) i) :
    ((Rc.E ν).Hiso i).symm (M.e ν i (redH ℓ X ν i x)) =
      MatCx.Hmap (Rc.S.red ν) i (((Rc.E (ν + 1)).Hiso i).symm (M.e (ν + 1) i x)) := by
  set z := ((Rc.E (ν + 1)).Hiso i).symm (M.e (ν + 1) i x) with hz
  have hy : M.e (ν + 1) i x = Hhom (Rc.E (ν + 1)).hf i z := by
    rw [hz, ← HEquiv.Hiso_apply, LinearEquiv.apply_symm_apply]
  have hf' : IsHom (Rc.S.C ν) ((M.Q.C (ν + 1)).map (redZ ν))
      fun j ↦ ((Rc.E (ν + 1)).f j).map (redZ ν) :=
    ((Rc.E (ν + 1)).hf.map (redZ ν)).congr (fun j ↦ by rw [MatCx.map_d]; exact Rc.S.red ν j)
      fun _ ↦ rfl
  rw [M.e_red, hy, Hmap_Hhom (Rc.S.red ν) (fun _ ↦ rfl) (Rc.E (ν + 1)).hf hf' (fun _ ↦ rfl),
    ← Hhom_comp_apply hf' (M.Q.cmp ν).hf,
    Hhom_eq_of_htpic (Rc.E ν).hf (hf'.comp (M.Q.cmp ν).hf) (Rc.E_red ν), ← HEquiv.Hiso_apply,
    LinearEquiv.symm_apply_apply]

lemma e_frob_strict (ν i : ℕ) (x : Hfin ℓ X ν i) :
    ((Rc.E ν).Hiso i).symm (M.e ν i (pullbackFin ℓ g ν i x)) =
      MatCx.Hendo (Rc.S.φ_endo ν) i (((Rc.E ν).Hiso i).symm (M.e ν i x)) := by
  set w := ((Rc.E ν).Hiso i).symm (M.e ν i x) with hw
  have hy : M.e ν i x = Hhom (Rc.E ν).hf i w := by
    rw [hw, ← HEquiv.Hiso_apply, LinearEquiv.apply_symm_apply]
  have hS : IsHom (Rc.S.C ν) (Rc.S.C ν) (Rc.S.φ ν) := Rc.S.φ_endo ν
  have hQ : IsHom (M.Q.C ν) (M.Q.C ν) (M.Q.φ ν) := M.Q.φ_endo ν
  rw [M.e_frob, hy]
  change ((Rc.E ν).Hiso i).symm (Hhom hQ i (Hhom (Rc.E ν).hf i w)) = Hhom hS i w
  rw [← Hhom_comp_apply (Rc.E ν).hf hQ,
    Hhom_eq_of_htpic (hS.comp (Rc.E ν).hf) ((Rc.E ν).hf.comp hQ) (Rc.E_frob ν),
    Hhom_comp_apply hS (Rc.E ν).hf, ← HEquiv.Hiso_apply, LinearEquiv.symm_apply_apply]

/-- The homotopy model obtained from a quasi-isomorphism model and a rectification of its system. -/
def toHtpyModel : HtpyModel ℓ X g N where
  r := Rc.r
  r_eq_zero := Rc.r_eq_zero
  S := Rc.S
  e ν i := (M.e ν i).trans ((Rc.E ν).Hiso i).symm.toAddEquiv
  e_red ν i x := M.e_red_strict Rc ν i x
  e_frob ν i x := M.e_frob_strict Rc ν i x

end QuasiIsoModel

section OfHtpy

variable {r : ℕ → ℕ} (S : HtpySystem ℓ r)

lemma cmpId_isHom (ν : ℕ) :
    IsHom ((S.C (ν + 1)).map (redZ ν)) (S.C ν) fun i ↦ (1 : Matrix (Fin (r i)) (Fin (r i)) _) :=
  fun i ↦ by rw [Matrix.one_mul, Matrix.mul_one, MatCx.map_d]; exact S.red ν i

lemma cmpId_isHom' (ν : ℕ) :
    IsHom (S.C ν) ((S.C (ν + 1)).map (redZ ν)) fun i ↦ (1 : Matrix (Fin (r i)) (Fin (r i)) _) :=
  fun i ↦ by rw [Matrix.one_mul, Matrix.mul_one, MatCx.map_d]; exact (S.red ν i).symm

/-- The identity homotopy equivalence between the reduction of `S.C (ν + 1)` and `S.C ν` in a homotopy system. -/
def cmpId (ν : ℕ) : HEquiv ((S.C (ν + 1)).map (redZ ν)) (S.C ν) :=
  HEquiv.ofInv _ _ (cmpId_isHom S ν) (cmpId_isHom' S ν) (fun _ ↦ Matrix.one_mul _)
    fun _ ↦ Matrix.one_mul _

lemma cmpId_φ (ν : ℕ) : Htpic ((S.C (ν + 1)).map (redZ ν)) (S.C ν)
    (fun i ↦ (cmpId S ν).f i * (S.φ (ν + 1) i).map (redZ ν)) fun i ↦ S.φ ν i * (cmpId S ν).f i := by
  refine Htpic.congr_cx (C := S.C ν) (D := S.C ν) ?_
    (fun i ↦ by rw [MatCx.map_d, S.red]) fun _ ↦ rfl
  refine ⟨fun j ↦ - S.σ ν j, fun i ↦ ?_⟩
  show S.φ ν i * 1 = 1 * (S.φ (ν + 1) i).map (redZ ν) + hcorr _ _ (fun j ↦ - S.σ ν j) i
  rw [Matrix.one_mul, Matrix.mul_one, S.φ_red, hcorr_neg, hcorr_self, add_neg_cancel_right]

/-- A homotopy system viewed as a quasi-isomorphism system, with identity equivalences. -/
def toQuasiIsoSystem (hr : ∀ i, N < i → r i = 0) : QuasiIsoSystem ℓ N where
  rk _ := r
  rk_eq_zero _ := hr
  C := S.C
  φ := S.φ
  φ_endo := S.φ_endo
  cmp := cmpId S
  φ_cmp := cmpId_φ S

lemma Hhom_cmpId_Hmap (ν i : ℕ) (y : (S.C (ν + 1)).H i) :
    Hhom (cmpId S ν).hf i
      (MatCx.Hmap (C := S.C (ν + 1)) (C' := (S.C (ν + 1)).map (redZ ν)) (f := redZ ν)
        (fun _ ↦ rfl) i y) = MatCx.Hmap (S.red ν) i y := by
  obtain ⟨z, rfl⟩ := (S.C (ν + 1)).cls_surjective i y
  change (S.C ν).cls (cycHom (cmpId S ν).hf i
      (MatCx.cycMap (C := S.C (ν + 1)) (C' := (S.C (ν + 1)).map (redZ ν)) (f := redZ ν)
        (fun _ ↦ rfl) i z)) = (S.C ν).cls (MatCx.cycMap (S.red ν) i z)
  congr 1
  refine Subtype.ext ?_
  rw [cycHom_coe]
  exact Matrix.one_mulVec _

end OfHtpy

/-- A homotopy model viewed as a quasi-isomorphism model. -/
def quasiIsoModelOfHtpy {X : Scheme.{u}} {g : X ⟶ X} (M : HtpyModel ℓ X g N) :
    QuasiIsoModel ℓ X g N where
  Q := toQuasiIsoSystem M.S M.r_eq_zero
  e := M.e
  e_red ν i x := (M.e_red ν i x).trans (Hhom_cmpId_Hmap M.S ν i _).symm
  e_frob := M.e_frob

section Weil

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]

/-- The predicate: every smooth, geometrically irreducible, projective variety of dimension `n` over a finite field of characteristic `p` has, after base change to an algebraic closure and with its geometric Frobenius, a quasi-isomorphism model in degrees `≤ 2 n` for `ℓ ≠ p`. -/
def QuasiIsoModelHyp : Prop :=
  ∀ (k : Type) [Field k] [Finite k] [CharP k p] (n : ℕ) (X : Scheme.{0})
    (f : X ⟶ Spec (.of k)), SmoothOfRelativeDimension n f → GeometricallyIrreducible f →
    IsProjectiveOver k f → ℓ ≠ p → Nonempty (QuasiIsoModel ℓ (geom f) (geomFrob p f) (2 * n))

end Weil

end WeilConjectures.TraceFormula.Minimal


