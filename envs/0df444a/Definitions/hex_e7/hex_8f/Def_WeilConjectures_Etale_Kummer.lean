-- Prove2me | Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
-- name    : WeilConjectures_Etale_Kummer
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:56:15.584855+00:00
-- url     : https://prove2.me/theorems/e78f1e2d-d1dd-59c4-97ec-19c03dd84826
-- title:
--   The Kummer sequence: multiplication by n on the multiplicative group is an epimorphism when n is invertible
-- statement:
--   - For a ring $R$, a unit $a$ and $n$ invertible in $R$: `Ring a n` $=R[t]/(t^n-a)$ is standard étale (`pair`, `equivRing`), faithfully flat, and $t$ is a unit with $t^n=a$.
--   - For a scheme $X$ with $n$ invertible: an étale map $j:\operatorname{Spec}R\to U$ and a unit $a$ on $U$ give an étale cover (`coverObj`, `coverArrow`, through `restrictUnit`, `coverRingHom`, `coverHom`) on which $a$ has an $n$-th root (`coverRoot`). Hence $n:\mathbb G_m\to\mathbb G_m$ is locally surjective, an epimorphism of étale sheaves, and $0\to\mu_n\to\mathbb G_m\xrightarrow{n}\mathbb G_m\to0$ (`shortComplex`) is short exact, with its long exact sequence of $\operatorname{Ext}(\mathbb Z,-)$ (`constZ`, `longSequence`).
-- source:
--   Standard (Kummer sequence). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Kummer sequence: multiplication by n on the multiplicative group is an epimorphism when n is invertible -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Kummer

section Ring

variable {R : Type*} [CommRing R] (a : Rˣ) (n : ℕ)

lemma monic [NeZero n] : (X ^ n - C (a : R)).Monic := monic_X_pow_sub_C _ (NeZero.ne n)

/-- The algebra `R[t] ⧸ (tⁿ - a)`. -/
abbrev Ring := AdjoinRoot (X ^ n - C (a : R))

variable [NeZero n] (hn : IsUnit (n : R))

/-- The standard étale pair `(tⁿ - a, 1)`. -/
def pair : StandardEtalePair R where
  f := X ^ n - C (a : R)
  monic_f := monic a n
  g := 1
  cond := by
    obtain ⟨u, hu⟩ := hn
    refine ⟨C ((u⁻¹ : Rˣ) * (a⁻¹ : Rˣ) : R) * X, -C ((a⁻¹ : Rˣ) : R), 0, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero, pow_zero]
    have h1 : ((m + 1 : ℕ) : R) * ((u⁻¹ : Rˣ) : R) = 1 := by rw [← hu]; simp
    have h2 : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := by simp
    simp only [Nat.add_sub_cancel]
    have : C ((m + 1 : ℕ) : R) * C ((u⁻¹ : Rˣ) : R) = 1 := by rw [← C_mul, h1, C_1]
    have h2' : C (a : R) * C ((a⁻¹ : Rˣ) : R) = 1 := by rw [← C_mul, h2, C_1]
    rw [C_mul]
    linear_combination (X ^ (m + 1) * C ((a⁻¹ : Rˣ) : R)) * this + h2'

/-- The map from `R[t] ⧸ (tⁿ - a)` to the standard étale algebra of `pair`. -/
def toPair : Ring a n →ₐ[R] (pair a n hn).Ring :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (pair a n hn).X (by
    have := (pair a n hn).hasMap_X.1
    rwa [aeval_def] at this)

/-- The map from the standard étale algebra of `pair` to `R[t] ⧸ (tⁿ - a)`. -/
def ofPair : (pair a n hn).Ring →ₐ[R] Ring a n :=
  (pair a n hn).lift (AdjoinRoot.root _) ⟨by rw [pair, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
    by simp [pair]⟩

lemma toPair_root : toPair a n hn (AdjoinRoot.root _) = (pair a n hn).X :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma ofPair_X : ofPair a n hn (pair a n hn).X = AdjoinRoot.root _ :=
  StandardEtalePair.lift_X _ _ _

/-- `R[t] ⧸ (tⁿ - a)` is the standard étale algebra of `pair`. -/
def equivRing : Ring a n ≃ₐ[R] (pair a n hn).Ring :=
  AlgEquiv.ofAlgHom (toPair a n hn) (ofPair a n hn)
    ((pair a n hn).hom_ext (by rw [AlgHom.comp_apply, ofPair_X, toPair_root]; rfl))
    (AdjoinRoot.algHom_ext (by rw [AlgHom.comp_apply, toPair_root, ofPair_X]; rfl))

include hn in

theorem etale : Algebra.Etale R (Ring a n) := by
  have : Algebra.IsStandardEtale R (Ring a n) :=
    Algebra.IsStandardEtale.of_equiv (equivRing a n hn).symm
  infer_instance

omit [NeZero n] in
lemma root_pow : AdjoinRoot.root (X ^ n - C (a : R)) ^ n = algebraMap R (Ring a n) a := by
  have := AdjoinRoot.eval₂_root (X ^ n - C (a : R))
  simpa [sub_eq_zero] using this

lemma isUnit_root : IsUnit (AdjoinRoot.root (X ^ n - C (a : R))) := by
  have h := (a.isUnit.map (algebraMap R (Ring a n)))
  rw [← root_pow] at h
  exact (isUnit_pow_iff (NeZero.ne n)).mp h

theorem faithfullyFlat : Module.FaithfullyFlat R (Ring a n) := by
  let b := (AdjoinRoot.powerBasis' (monic a n)).basis
  have : Module.Free R (Ring a n) := .of_basis b
  rcases subsingleton_or_nontrivial R with hR | hR
  · refine Module.FaithfullyFlat.of_comap_surjective (fun p ↦ ?_)
    have : (1 : R) ∈ p.asIdeal := by rw [Subsingleton.elim (1 : R) 0]; exact p.asIdeal.zero_mem
    exact (p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)).elim
  · have hdeg : 0 < (AdjoinRoot.powerBasis' (monic a n)).dim := by
      simp [AdjoinRoot.powerBasis', Nat.pos_of_ne_zero (NeZero.ne n)]
    have : Nontrivial (Ring a n) := nontrivial_of_ne _ _ (b.ne_zero ⟨0, hdeg⟩)
    infer_instance

end Ring

variable {X : Scheme.{u}} (n : ℕ) [NeZero n] (hn : IsUnit (n : Γ(X, ⊤)))

lemma mem_of_jointly_surjective {U : X.Etale} (S : Sieve U) {ι : Type*} (Z : ι → X.Etale)
    (g : ∀ i, Z i ⟶ U) (hg : ∀ i, S (g i)) (hsurj : ⋃ i, Set.range (g i).left = Set.univ) :
    S ∈ Scheme.smallEtaleTopology X U := by
  refine GrothendieckTopology.superset_covering _ ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr hsurj)
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact hg i

omit [NeZero n] in
variable {n} in
include hn in

lemma isUnit_natCast_of_hom {Y : Scheme.{u}} (f : Y ⟶ X) : IsUnit (n : Γ(Y, ⊤)) := by
  simpa using hn.map f.appTop.hom

lemma appTop_SpecMap_apply {R S : CommRingCat.{u}} (φ : R ⟶ S) (y : Γ(Spec R, ⊤)) :
    (Spec.map φ).appTop y = (Scheme.ΓSpecIso S).inv (φ ((Scheme.ΓSpecIso R).hom y)) := by
  have := congr($(Scheme.ΓSpecIso_naturality φ).hom y)
  rw [CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply] at this
  rw [← this]
  exact (Iso.hom_inv_id_apply (Scheme.ΓSpecIso S) _).symm

section Cover

variable {U : X.Etale} (a : Γ(U.left, ⊤)ˣ) {R : CommRingCat.{u}} (j : Spec R ⟶ U.left)

/-- The unit `a` restricted along `j : Spec R ⟶ U`. -/
def restrictUnit : Rˣ :=
  Units.map ((Scheme.ΓSpecIso R).hom.hom.toMonoidHom.comp j.appTop.hom) a

/-- The ring map `R → R[t] ⧸ (tⁿ - a)`. -/
def coverRingHom : R ⟶ CommRingCat.of (Ring (restrictUnit a j) n) :=
  CommRingCat.ofHom (algebraMap _ _)

/-- The étale map `Spec (R[t] ⧸ (tⁿ - a)) ⟶ U`. -/
def coverHom : Spec (CommRingCat.of (Ring (restrictUnit a j) n)) ⟶ U.left :=
  Spec.map (coverRingHom n a j) ≫ j

include hn in
lemma etale_coverRingHom : (coverRingHom n a j).hom.Etale := by
  have hn' : IsUnit (n : R) := by
    have := isUnit_natCast_of_hom hn (j ≫ U.hom)
    simpa using this.map (Scheme.ΓSpecIso R).hom.hom
  have := etale (restrictUnit a j) n hn'
  rw [coverRingHom, CommRingCat.hom_ofHom]
  exact RingHom.etale_algebraMap.mpr this

include hn in
lemma etale_coverHom [Etale j] : Etale (coverHom n a j) := by
  have : Etale (Spec.map (coverRingHom n a j)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (etale_coverRingHom n hn a j)
  unfold coverHom; infer_instance

lemma surjective_coverRingHom : Surjective (Spec.map (coverRingHom n a j)) := by
  have := faithfullyFlat (restrictUnit a j) n
  refine ((flat_and_surjective_SpecMap_iff (coverRingHom n a j)).mpr ?_).2
  rw [coverRingHom, CommRingCat.hom_ofHom]
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr this

variable [Etale j]

/-- The Kummer cover, as an object of the small étale site. -/
def coverObj : X.Etale :=
  have := etale_coverHom n hn a j
  Scheme.Etale.mk (coverHom n a j ≫ U.hom)

/-- The Kummer cover, as a morphism to `U` in the small étale site. -/
def coverArrow : coverObj n hn a j ⟶ U :=
  MorphismProperty.Over.homMk (coverHom n a j) rfl trivial

/-- An `n`-th root of `a` on the Kummer cover. -/
def coverRoot : Γ((coverObj n hn a j).left, ⊤)ˣ :=
  (isUnit_root (restrictUnit a j) n).unit.map (Scheme.ΓSpecIso _).inv.hom.toMonoidHom

lemma coverRoot_pow :
    ((coverRoot n hn a j ^ n : Γ((coverObj n hn a j).left, ⊤)ˣ) : Γ((coverObj n hn a j).left, ⊤)) =
      (coverHom n a j).appTop (a : Γ(U.left, ⊤)) := by
  change ((Scheme.ΓSpecIso _).inv (AdjoinRoot.root _)) ^ n =
    (coverHom n a j).appTop (a : Γ(U.left, ⊤))
  rw [← map_pow, root_pow, coverHom, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, appTop_SpecMap_apply]
  rfl

end Cover

include hn in

theorem isLocallySurjective :
    Presheaf.IsLocallySurjective (Scheme.smallEtaleTopology X) (n • 𝟙 (Gm X)).hom where
  imageSieve_mem {U} s := by
    refine mem_of_jointly_surjective _ (fun i ↦ coverObj n hn (Gm.unit X s) (U.left.affineOpenCover.f i))
      (fun i ↦ coverArrow n hn _ _) (fun i ↦ ⟨Gm.mk X (coverRoot n hn _ _), ?_⟩) ?_
    · rw [Gm.nsmul_app]
      apply Gm.unit_injective
      ext1
      rw [Gm.unit_nsmul, Gm.unit_mk, coverRoot_pow, Gm.unit_map]
      rfl
    · refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨y, hy⟩ := U.left.affineOpenCover.covers x
      obtain ⟨z, hz⟩ := (surjective_coverRingHom n (Gm.unit X s) _).surj y
      refine Set.mem_iUnion.mpr ⟨U.left.affineOpenCover.idx x, z, ?_⟩
      change (coverHom n (Gm.unit X s) _) z = x
      rw [coverHom, Scheme.Hom.comp_apply, hz, hy]

include hn in

theorem epi : Epi (n • 𝟙 (Gm X)) := by
  have := isLocallySurjective n hn
  exact (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1} (n • 𝟙 (Gm X))).mp this

variable (X) in

/-- The Kummer sequence `μₙ → 𝔾_m → 𝔾_m`. -/
abbrev shortComplex : ShortComplex (FiniteFields.Etale.SmallEtaleAbelianSheaf X) :=
  ShortComplex.mk (kernel.ι (n • 𝟙 (Gm X))) (n • 𝟙 (Gm X)) (kernel.condition _)

include hn in

theorem shortExact : (shortComplex X n).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  mono_f := inferInstance
  epi_g := epi n hn

/-- The constant sheaf `ℤ`. -/
abbrev constZ (X : Scheme.{u}) : FiniteFields.Etale.SmallEtaleAbelianSheaf X :=
  (constantSheaf (Scheme.smallEtaleTopology X) Ab.{u + 1}).obj (AddCommGrpCat.of (ULift ℤ))

/-- The long exact sequence of `Ext(ℤ, -)` of the Kummer sequence. -/
abbrev longSequence (i : ℕ) : ComposableArrows AddCommGrpCat.{u + 1} 5 :=
  Abelian.Ext.covariantSequence (constZ X) (shortExact n hn) i (i + 1) rfl

theorem longSequence_exact (i : ℕ) : (longSequence n hn i).Exact :=
  Abelian.Ext.covariantSequence_exact _ _ _ _ _

end Kummer

end WeilConjectures.Etale


