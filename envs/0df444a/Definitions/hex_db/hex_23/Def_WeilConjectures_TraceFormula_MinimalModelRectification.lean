-- Prove2me | Definitions.hex_db.hex_23.Def_WeilConjectures_TraceFormula_MinimalModelRectification
-- name    : WeilConjectures_TraceFormula_MinimalModelRectification
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T06:22:56.955788+00:00
-- url     : https://prove2.me/theorems/db2368a3-b383-4658-a4ad-400e4af3126a
-- title:
--   Minimal matrix complexes over Z/ℓ^(ν+1), and rectification of a system of complexes with endomorphisms compatible up to homotopy
-- statement:
--   Fix a prime $\ell$ and write $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$, $\mathrm{red}_\nu:\Lambda_{\nu+1}\to\Lambda_\nu$ for reduction. Matrix complexes, maps, homotopies, homotopy equivalences and homotopy systems are as in `MatrixComplex`, `MatrixComplexHomotopy` and `HomotopyLevelSystem`.
--
--   - A matrix complex over $\Lambda_\nu$ is **minimal** if all its differentials vanish modulo $\ell$. Minimality is preserved by reduction. A square matrix over $\Lambda_\nu$ is invertible as soon as its determinant is nonzero modulo $\ell$; consequently, if $C$ is minimal, every self-map $g$ of $C$ homotopic to the identity has invertible components (the correction of a homotopy between minimal complexes vanishes modulo $\ell$).
--   - A **quasi-isomorphism system** in degrees $\le N$ consists of matrix complexes $C_\nu$ over $\Lambda_\nu$ (ranks vanishing above $N$), endomorphisms $\varphi_\nu$ of $C_\nu$, homotopy equivalences $\mathrm{red}_\nu(C_{\nu+1})\simeq C_\nu$, and homotopies making these equivalences compatible with the $\varphi_\nu$.
--   - A **minimal model** of a complex $C$ over $\Lambda_\nu$ in degrees $\le N$ is a minimal complex $M$ (ranks vanishing above $N$) with a homotopy equivalence $M\simeq C$. `MinimalModelHyp ℓ` is the **predicate** that every complex over every $\Lambda_\nu$ with ranks vanishing above $N$ has a minimal model in degrees $\le N$. It is a definition; it is not proved here.
--   - **Rectification.** Given a minimal model of each $C_\nu$, one builds by induction on $\nu$ minimal complexes $D_\nu$ of constant ranks with homotopy equivalences $D_\nu\simeq C_\nu$ and $\mathrm{red}_\nu(D_{\nu+1})=D_\nu$ **exactly**: at each step the composite equivalence between the reduction of the next minimal model and $D_\nu$ is lifted entrywise to $\Lambda_{\nu+1}$; the lifts are invertible by minimality, and conjugating the next minimal model by them gives $D_{\nu+1}$. The transported endomorphisms of $D_\nu$ reduce to each other up to explicit homotopies, so the result is a homotopy system (as in `HomotopyLevelSystem`) of minimal complexes, with equivalences to the $C_\nu$ compatible with the $\varphi_\nu$ and with the reductions up to homotopy.
--
--   This serves to realize the Frobenius endomorphisms of the complexes $R\Gamma_c(X,\mathbb Z/\ell^{n+1})$ by endomorphisms of complexes that reduce to each other, as used in the source.
--
--   **Formalization Note.** Matrices are indexed by `Fin`; the lifts use `Function.surjInv` and the homotopies of the result `Classical.choose`, both choices. The degree-$0$ convention of `MatrixComplex` is kept.
-- source:
--   Auxiliary construction of this formalization (minimal complexes over $\mathbb Z/\ell^{\nu+1}$, lifting step by step); it serves P. Deligne, Cohomologie étale (SGA 4½), Lecture Notes in Mathematics 569, Springer, 1977, « Rapport sur la formule des traces », 4.13, pp. 97–98, where the endomorphisms $F^*$ of the complexes $K_n$ are realized, via SGA 5 XV 3.3, by endomorphisms of complexes that reduce to each other. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_d7.hex_38.Def_WeilConjectures_TraceFormula_PerfectModel
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Minimal matrix complexes over Z/ℓ^(ν+1), and rectification of a system of complexes with endomorphisms compatible up to homotopy -/

noncomputable section

open Matrix

namespace WeilConjectures.TraceFormula.Minimal

open WeilConjectures.Etale WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Assembly

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- Reduction `ZMod (ℓ ^ (ν + 1)) → ZMod ℓ`. -/
abbrev resZ (ν : ℕ) : ZMod (ℓ ^ (ν + 1)) →+* ZMod ℓ :=
  ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero ν)) (ZMod ℓ)

lemma resZ_redZ (ν : ℕ) (x : ZMod (ℓ ^ (ν + 1 + 1))) : resZ ν (redZ ν x) = resZ (ν + 1) x := by
  rw [← RingHom.comp_apply]
  congr 1
  exact Subsingleton.elim _ _

lemma isUnit_of_resZ_ne_zero {ν : ℕ} {x : ZMod (ℓ ^ (ν + 1))} (h : resZ ν x ≠ 0) : IsUnit x := by
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : ℓ.Prime) (Nat.succ_pos ν)).mpr h

lemma isUnit_det_of_resZ {ν : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod (ℓ ^ (ν + 1)))} (h : (A.map (resZ ν)).det ≠ 0) : IsUnit A.det :=
  isUnit_of_resZ_ne_zero (by rwa [RingHom.map_det])

lemma isUnit_det_of_map {ν : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n (ZMod (ℓ ^ (ν + 1 + 1)))} (h : IsUnit (A.map (redZ ν)).det) : IsUnit A.det := by
  refine isUnit_of_resZ_ne_zero ?_
  rw [← resZ_redZ, RingHom.map_det]
  exact ((h.map (resZ ν)).ne_zero)

/-- A matrix complex over `ZMod (ℓ ^ (ν + 1))` is minimal: all its differentials vanish modulo `ℓ`. -/
def IsMinimal {ν : ℕ} {r : ℕ → ℕ} (C : MatCx (ZMod (ℓ ^ (ν + 1))) r) : Prop :=
  ∀ i, (C.d i).map (resZ ν) = 0

lemma IsMinimal.map {ν : ℕ} {r : ℕ → ℕ} {C : MatCx (ZMod (ℓ ^ (ν + 1 + 1))) r} (hC : IsMinimal C) :
    IsMinimal (C.map (redZ ν)) := fun i ↦ by
  rw [MatCx.map_d, Matrix.map_map]
  have : (resZ ν ∘ redZ ν : ZMod (ℓ ^ (ν + 1 + 1)) → ZMod ℓ) = resZ (ν + 1) :=
    funext (resZ_redZ ν)
  rw [this]
  exact hC i

lemma hcorr_map_resZ {ν : ℕ} {r r' : ℕ → ℕ} {C : MatCx (ZMod (ℓ ^ (ν + 1))) r}
    {D : MatCx (ZMod (ℓ ^ (ν + 1))) r'} (hC : IsMinimal C) (hD : IsMinimal D)
    (s : ∀ i, Matrix (Fin (r' i)) (Fin (r (i + 1))) (ZMod (ℓ ^ (ν + 1)))) (i : ℕ) :
    (hcorr C D s i).map (resZ ν) = 0 := by
  rw [hcorr_map]
  cases i with
  | zero => simp only [hcorr, MatCx.map_d, hC 0, Matrix.mul_zero]
  | succ i => simp only [hcorr, MatCx.map_d, hC (i + 1), hD i, Matrix.mul_zero, Matrix.zero_mul,
      add_zero]

lemma isUnit_det_of_htpic_one {ν : ℕ} {r : ℕ → ℕ} {C : MatCx (ZMod (ℓ ^ (ν + 1))) r}
    (hC : IsMinimal C) {g : ∀ i, Matrix (Fin (r i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1)))}
    (h : Htpic C C (fun _ ↦ 1) g) (i : ℕ) : IsUnit (g i).det := by
  obtain ⟨s, hs⟩ := h
  refine isUnit_det_of_resZ ?_
  rw [hs i, Matrix.map_add _ (map_add _), hcorr_map_resZ hC hC, add_zero,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one]
  exact one_ne_zero

lemma hcorr_self {R : Type*} [CommRing R] {r : ℕ → ℕ} (C : MatCx R r)
    (s : ∀ i, Matrix (Fin (r i)) (Fin (r (i + 1))) R) : hcorr C C s = htpy C s := by
  funext i
  cases i <;> rfl

/-- A system of matrix complexes `C ν` over `ZMod (ℓ ^ (ν + 1))` with ranks vanishing above `N`, endomorphisms `φ ν`, homotopy equivalences from the reduction of `C (ν + 1)` to `C ν`, compatible with the `φ` up to homotopy. -/
structure QuasiIsoSystem (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ) where

  rk : ℕ → ℕ → ℕ
  rk_eq_zero : ∀ ν i, N < i → rk ν i = 0

  C : ∀ ν, MatCx (ZMod (ℓ ^ (ν + 1))) (rk ν)

  φ : ∀ ν i, Matrix (Fin (rk ν i)) (Fin (rk ν i)) (ZMod (ℓ ^ (ν + 1)))
  φ_endo : ∀ ν, (C ν).IsEndo (φ ν)

  cmp : ∀ ν, HEquiv ((C (ν + 1)).map (redZ ν)) (C ν)

  φ_cmp : ∀ ν, Htpic ((C (ν + 1)).map (redZ ν)) (C ν)
    (fun i ↦ (cmp ν).f i * (φ (ν + 1) i).map (redZ ν)) (fun i ↦ φ ν i * (cmp ν).f i)

/-- A minimal model of `C` in degrees `≤ N`: a minimal matrix complex with ranks vanishing above `N` and a homotopy equivalence to `C`. -/
structure MinModel {ν : ℕ} {r : ℕ → ℕ} (C : MatCx (ZMod (ℓ ^ (ν + 1))) r) (N : ℕ) where

  r' : ℕ → ℕ
  r'_eq_zero : ∀ i, N < i → r' i = 0

  M : MatCx (ZMod (ℓ ^ (ν + 1))) r'
  min : IsMinimal M

  H : HEquiv M C

/-- The predicate: every matrix complex over every `ZMod (ℓ ^ (ν + 1))` with ranks vanishing above `N` has a minimal model in degrees `≤ N`. -/
def MinimalModelHyp (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (ν N : ℕ) (r : ℕ → ℕ) (C : MatCx (ZMod (ℓ ^ (ν + 1))) r), (∀ i, N < i → r i = 0) →
    Nonempty (MinModel C N)

/-- A minimal complex is its own minimal model. -/
def MinModel.self {ν N : ℕ} {r : ℕ → ℕ} {C : MatCx (ZMod (ℓ ^ (ν + 1))) r}
    (hr : ∀ i, N < i → r i = 0) (hC : IsMinimal C) : MinModel C N :=
  ⟨r, hr, C, hC, HEquiv.refl C⟩

variable {N : ℕ} {Q : QuasiIsoSystem ℓ N} {r : ℕ → ℕ}

/-- Stage `ν` of the rectification: a minimal complex `D` of ranks `r` with a homotopy equivalence to `Q.C ν`. -/
structure Stage (Q : QuasiIsoSystem ℓ N) (r : ℕ → ℕ) (ν : ℕ) where

  D : MatCx (ZMod (ℓ ^ (ν + 1))) r
  min : IsMinimal D

  E : HEquiv D (Q.C ν)

namespace Stage

variable {ν : ℕ} (T : Stage Q r ν) (MM : MinModel (Q.C (ν + 1)) N)

/-- The endomorphism of `D` transported from `Q.φ ν` through the homotopy equivalence. -/
def φ (i : ℕ) : Matrix (Fin (r i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1))) :=
  T.E.g i * (Q.φ ν i * T.E.f i)

lemma φ_isHom : IsHom T.D T.D T.φ := (T.E.hf.comp (Q.φ_endo ν)).comp T.E.hg

/-- The composite homotopy equivalence from the reduction of the next minimal model to `D`. -/
def K : HEquiv (MM.M.map (redZ ν)) T.D :=
  ((MM.H.map (redZ ν)).trans (Q.cmp ν)).trans T.E.symm

lemma K_f (i : ℕ) : (T.K MM).f i = T.E.g i * ((Q.cmp ν).f i * (MM.H.f i).map (redZ ν)) := rfl

/-- An entrywise lift to `ZMod (ℓ ^ (ν + 1 + 1))` of the first component of `K`. -/
def F (i : ℕ) : Matrix (Fin (r i)) (Fin (MM.r' i)) (ZMod (ℓ ^ (ν + 1 + 1))) :=
  HtpySystem.liftMat ν ((T.K MM).f i)

/-- An entrywise lift to `ZMod (ℓ ^ (ν + 1 + 1))` of the second component of `K`. -/
def G0 (i : ℕ) : Matrix (Fin (MM.r' i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1 + 1))) :=
  HtpySystem.liftMat ν ((T.K MM).g i)

lemma F_map (i : ℕ) : (T.F MM i).map (redZ ν) = (T.K MM).f i := HtpySystem.liftMat_map ν _

lemma G0_map (i : ℕ) : (T.G0 MM i).map (redZ ν) = (T.K MM).g i := HtpySystem.liftMat_map ν _

lemma isUnit_FG0 (i : ℕ) : IsUnit (T.F MM i * T.G0 MM i).det := by
  refine isUnit_det_of_map ?_
  rw [Matrix.map_mul, F_map, G0_map]
  exact isUnit_det_of_htpic_one T.min (T.K MM).fg i

lemma isUnit_G0F (i : ℕ) : IsUnit (T.G0 MM i * T.F MM i).det := by
  refine isUnit_det_of_map ?_
  rw [Matrix.map_mul, F_map, G0_map]
  exact isUnit_det_of_htpic_one MM.min.map (T.K MM).gf i

/-- The inverse of `F`, obtained by correcting `G0`. -/
def G (i : ℕ) : Matrix (Fin (MM.r' i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1 + 1))) :=
  T.G0 MM i * (T.F MM i * T.G0 MM i)⁻¹

lemma FG (i : ℕ) : T.F MM i * T.G MM i = 1 := by
  rw [G, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (T.isUnit_FG0 MM i)]

lemma GF (i : ℕ) : T.G MM i * T.F MM i = 1 := by
  have hL : ((T.G0 MM i * T.F MM i)⁻¹ * T.G0 MM i) * T.F MM i = 1 := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (T.isUnit_G0F MM i)]
  have hG : T.G MM i = (T.G0 MM i * T.F MM i)⁻¹ * T.G0 MM i := by
    calc T.G MM i = (((T.G0 MM i * T.F MM i)⁻¹ * T.G0 MM i) * T.F MM i) * T.G MM i := by
          rw [hL, Matrix.one_mul]
      _ = ((T.G0 MM i * T.F MM i)⁻¹ * T.G0 MM i) * (T.F MM i * T.G MM i) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [FG, Matrix.mul_one]
  rw [hG, hL]

/-- The next minimal complex: the next minimal model conjugated by `F` and `G`; it reduces exactly to `D`. -/
def nextD : MatCx (ZMod (ℓ ^ (ν + 1 + 1))) r where
  d i := T.F MM (i + 1) * MM.M.d i * T.G MM i
  d_d i := by
    calc T.F MM (i + 1 + 1) * MM.M.d (i + 1) * T.G MM (i + 1) * (T.F MM (i + 1) * MM.M.d i * T.G MM i)
        = T.F MM (i + 1 + 1) * MM.M.d (i + 1) * (T.G MM (i + 1) * T.F MM (i + 1)) * MM.M.d i *
            T.G MM i := by simp only [Matrix.mul_assoc]
      _ = T.F MM (i + 1 + 1) * (MM.M.d (i + 1) * MM.M.d i) * T.G MM i := by
          rw [GF, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [MM.M.d_d, Matrix.mul_zero, Matrix.zero_mul]

lemma nextD_d (i : ℕ) : (T.nextD MM).d i = T.F MM (i + 1) * MM.M.d i * T.G MM i := rfl

lemma nextD_red (i : ℕ) : ((T.nextD MM).d i).map (redZ ν) = T.D.d i := by
  rw [nextD_d, Matrix.map_mul, Matrix.map_mul, F_map]
  have hK : (T.K MM).f (i + 1) * (MM.M.d i).map (redZ ν) = T.D.d i * (T.K MM).f i := by
    have := (T.K MM).hf i
    rwa [MatCx.map_d] at this
  rw [hK, Matrix.mul_assoc, ← T.F_map MM i, ← Matrix.map_mul, FG,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

lemma nextD_min : IsMinimal (T.nextD MM) := fun i ↦ by
  rw [nextD_d, Matrix.map_mul, Matrix.map_mul, MM.min i, Matrix.mul_zero, Matrix.zero_mul]

lemma G_isHom : IsHom (T.nextD MM) MM.M (T.G MM) := fun i ↦ by
  rw [nextD_d, ← Matrix.mul_assoc, ← Matrix.mul_assoc, GF, Matrix.one_mul]

lemma F_isHom : IsHom MM.M (T.nextD MM) (T.F MM) := fun i ↦ by
  rw [nextD_d, Matrix.mul_assoc _ (T.G MM i), GF, Matrix.mul_one]

/-- Stage `ν + 1` of the rectification. -/
def next : Stage Q r (ν + 1) where
  D := T.nextD MM
  min := T.nextD_min MM
  E := (HEquiv.ofInv (T.G MM) (T.F MM) (T.G_isHom MM) (T.F_isHom MM) (T.FG MM) (T.GF MM)).trans MM.H

lemma next_E_f (i : ℕ) : (T.next MM).E.f i = MM.H.f i * T.G MM i := rfl

/-- The reduction of `G` to `ZMod (ℓ ^ (ν + 1))`. -/
abbrev Gm (i : ℕ) : Matrix (Fin (MM.r' i)) (Fin (r i)) (ZMod (ℓ ^ (ν + 1))) :=
  (T.G MM i).map (redZ ν)

lemma Gm_isHom : IsHom T.D (MM.M.map (redZ ν)) (T.Gm MM) :=
  ((T.G_isHom MM).map (redZ ν)).congr (fun i ↦ by rw [MatCx.map_d]; exact T.nextD_red MM i)
    fun _ ↦ rfl

lemma KGm (i : ℕ) : T.E.g i * ((Q.cmp ν).f i * ((MM.H.f i).map (redZ ν) * T.Gm MM i)) = 1 := by
  have h := congrArg (fun A ↦ A.map (redZ ν)) (T.FG MM i)
  simp only [Matrix.map_mul, F_map, Matrix.map_one _ (map_zero _) (map_one _)] at h
  rw [K_f] at h
  simpa only [Matrix.mul_assoc] using h

theorem next_red_htpic : Htpic T.D (Q.C ν) T.E.f
    (fun i ↦ (Q.cmp ν).f i * ((T.next MM).E.f i).map (redZ ν)) := by
  have hX : IsHom T.D (Q.C ν)
      (fun i ↦ (Q.cmp ν).f i * ((MM.H.f i).map (redZ ν) * T.Gm MM i)) :=
    ((T.Gm_isHom MM).comp (MM.H.hf.map (redZ ν))).comp (Q.cmp ν).hf
  have h1 := T.E.fg.comp_right hX
  refine (h1.congr (fun i ↦ Matrix.one_mul _) fun i ↦ ?_).symm.congr (fun _ ↦ rfl) fun i ↦ ?_
  · rw [Matrix.mul_assoc, KGm, Matrix.mul_one]
  · rw [next_E_f, Matrix.map_mul]

theorem next_φ_htpic : Htpic T.D T.D T.φ (fun i ↦ ((T.next MM).φ i).map (redZ ν)) := by
  have hA : IsHom T.D ((Q.C (ν + 1)).map (redZ ν)) fun i ↦ ((T.next MM).E.f i).map (redZ ν) :=
    ((T.next MM).E.hf.map (redZ ν)).congr (fun i ↦ by rw [MatCx.map_d]; exact T.nextD_red MM i)
      fun _ ↦ rfl
  have hB : IsHom ((Q.C (ν + 1)).map (redZ ν)) T.D fun i ↦ ((T.next MM).E.g i).map (redZ ν) :=
    ((T.next MM).E.hg.map (redZ ν)).congr (fun _ ↦ rfl) fun i ↦ by
      rw [MatCx.map_d]; exact T.nextD_red MM i
  have hAB := ((T.next MM).E.map (redZ ν)).fg
  have hsq := T.next_red_htpic MM
  have hY : IsHom (Q.C ν) T.D fun i ↦ T.E.g i * Q.φ ν i :=
    (IsHom.endo_iff.mpr (Q.φ_endo ν)).comp T.E.hg
  have hEc : IsHom ((Q.C (ν + 1)).map (redZ ν)) T.D fun i ↦ T.E.g i * (Q.cmp ν).f i :=
    (Q.cmp ν).hf.comp T.E.hg
  have hφA : IsHom T.D ((Q.C (ν + 1)).map (redZ ν))
      fun i ↦ (Q.φ (ν + 1) i).map (redZ ν) * ((T.next MM).E.f i).map (redZ ν) :=
    hA.comp ((IsHom.endo_iff.mpr (Q.φ_endo (ν + 1))).map (redZ ν))

  have s1 : Htpic T.D T.D T.φ fun i ↦
      T.E.g i * (Q.φ ν i * ((Q.cmp ν).f i * ((T.next MM).E.f i).map (redZ ν))) :=
    (hsq.comp_left hY).congr (fun i ↦ by simp only [φ, Matrix.mul_assoc])
      fun i ↦ by simp only [Matrix.mul_assoc]

  have s2 : Htpic T.D T.D
      (fun i ↦ T.E.g i * (Q.φ ν i * ((Q.cmp ν).f i * ((T.next MM).E.f i).map (redZ ν))))
      fun i ↦ T.E.g i * ((Q.cmp ν).f i *
        ((Q.φ (ν + 1) i).map (redZ ν) * ((T.next MM).E.f i).map (redZ ν))) :=
    (((Q.φ_cmp ν).symm.comp_right hA).comp_left T.E.hg).congr
      (fun i ↦ by simp only [Matrix.mul_assoc]) fun i ↦ by simp only [Matrix.mul_assoc]

  have t1 : Htpic ((Q.C (ν + 1)).map (redZ ν)) T.D (fun i ↦ T.E.g i * (Q.cmp ν).f i)
      fun i ↦ T.E.g i * ((Q.cmp ν).f i *
        (((T.next MM).E.f i).map (redZ ν) * ((T.next MM).E.g i).map (redZ ν))) :=
    (hAB.comp_left hEc).congr (fun i ↦ Matrix.mul_one _) fun i ↦ by
      rw [Matrix.mul_assoc]; rfl
  have t2 : Htpic ((Q.C (ν + 1)).map (redZ ν)) T.D
      (fun i ↦ T.E.g i * ((Q.cmp ν).f i *
        (((T.next MM).E.f i).map (redZ ν) * ((T.next MM).E.g i).map (redZ ν))))
      fun i ↦ T.E.g i * T.E.f i * ((T.next MM).E.g i).map (redZ ν) :=
    ((hsq.symm.comp_left T.E.hg).comp_right hB).congr (fun i ↦ by simp only [Matrix.mul_assoc])
      fun _ ↦ rfl
  have t3 : Htpic ((Q.C (ν + 1)).map (redZ ν)) T.D
      (fun i ↦ T.E.g i * T.E.f i * ((T.next MM).E.g i).map (redZ ν))
      fun i ↦ ((T.next MM).E.g i).map (redZ ν) :=
    (T.E.gf.comp_right hB).symm.congr (fun _ ↦ rfl) fun i ↦ Matrix.one_mul _
  have s3 := (t1.trans t2).trans t3
  have s4 : Htpic T.D T.D
      (fun i ↦ T.E.g i * ((Q.cmp ν).f i *
        ((Q.φ (ν + 1) i).map (redZ ν) * ((T.next MM).E.f i).map (redZ ν))))
      fun i ↦ ((T.next MM).φ i).map (redZ ν) :=
    (s3.comp_right hφA).congr (fun i ↦ by simp only [Matrix.mul_assoc]) fun i ↦ by
      simp only [φ, Matrix.map_mul]
  exact (s1.trans s2).trans s4

end Stage

/-- A rectification of `Q`: a homotopy system of minimal complexes with homotopy equivalences to the `Q.C ν`, compatible with the endomorphisms and with the reductions up to homotopy. -/
structure Rectified (Q : QuasiIsoSystem ℓ N) where

  r : ℕ → ℕ
  r_eq_zero : ∀ i, N < i → r i = 0

  S : HtpySystem ℓ r
  S_min : ∀ ν, IsMinimal (S.C ν)

  E : ∀ ν, HEquiv (S.C ν) (Q.C ν)
  E_frob : ∀ ν, Htpic (S.C ν) (Q.C ν) (fun i ↦ (E ν).f i * S.φ ν i) fun i ↦ Q.φ ν i * (E ν).f i
  E_red : ∀ ν, Htpic (S.C ν) (Q.C ν) (E ν).f
    fun i ↦ (Q.cmp ν).f i * ((E (ν + 1)).f i).map (redZ ν)

/-- The stages of the rectification, defined by induction on `ν` from a choice of minimal models. -/
def stages (Q : QuasiIsoSystem ℓ N) (mm : ∀ ν, MinModel (Q.C ν) N) : ∀ ν, Stage Q (mm 0).r' ν
  | 0 => ⟨(mm 0).M, (mm 0).min, (mm 0).H⟩
  | ν + 1 => (stages Q mm ν).next (mm (ν + 1))

/-- The rectification of `Q` built from a choice of minimal models of the `Q.C ν`. -/
def rectifyOf (Q : QuasiIsoSystem ℓ N) (mm : ∀ ν, MinModel (Q.C ν) N) : Rectified Q where
  r := (mm 0).r'
  r_eq_zero := (mm 0).r'_eq_zero
  S :=
    { C := fun ν ↦ (stages Q mm ν).D
      red := fun ν i ↦ (stages Q mm ν).nextD_red (mm (ν + 1)) i
      φ := fun ν ↦ (stages Q mm ν).φ
      φ_endo := fun ν ↦ (stages Q mm ν).φ_isHom
      σ := fun ν ↦ Classical.choose ((stages Q mm ν).next_φ_htpic (mm (ν + 1)))
      φ_red := fun ν i ↦ by
        have h := Classical.choose_spec ((stages Q mm ν).next_φ_htpic (mm (ν + 1))) i
        rw [hcorr_self] at h
        exact h }
  S_min ν := (stages Q mm ν).min
  E ν := (stages Q mm ν).E
  E_frob ν := by
    have hZ : IsHom (stages Q mm ν).D (Q.C ν) fun i ↦ Q.φ ν i * (stages Q mm ν).E.f i :=
      (stages Q mm ν).E.hf.comp (Q.φ_endo ν)
    exact ((stages Q mm ν).E.fg.comp_right hZ).symm.congr
      (fun i ↦ by simp only [Stage.φ, Matrix.mul_assoc]) fun i ↦ Matrix.one_mul _
  E_red ν := (stages Q mm ν).next_red_htpic (mm (ν + 1))

end WeilConjectures.TraceFormula.Minimal


