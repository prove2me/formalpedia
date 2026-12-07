-- Prove2me | Definitions.hex_17.hex_f1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_EquivalenceHeavy2
-- name    : FiniteFields_Etale_HenselianEtaleEquivalence_EquivalenceHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:27:13.879074+00:00
-- url     : https://prove2.me/theorems/17f126e3-2bd8-5231-9576-67f76e3eb689
-- title:
--   For a henselian pair $(A,I)$ and étale $B$, $\operatorname{Hom}_A(B,A)\to\operatorname{Hom}_A(B,A/I)$ is bijective
-- statement:
--   Let $(A,I)$ be a henselian pair (Mathlib's `HenselianRing A I`) and $B$ an étale $A$-algebra.
--
--   `henselianEtaleHomEquiv` is the bijection $$\operatorname{Hom}_{A\text{-alg}}(B,A)\xrightarrow{\ \sim\ }\operatorname{Hom}_{A\text{-alg}}(B,A/I),\qquad h\mapsto (A\to A/I)\circ h .$$ Injectivity is the uniqueness of lifts; surjectivity is proved by Gabber's argument: one finds a finite subalgebra $S$ of the integral closure of $A$ in $B$ and an element $g\in S$ satisfying a monic equation $p(g)=0$ with $p\equiv (X-1)X^k\bmod I$, and a root of $p$ congruent to $1$ modulo $I$ produces the lift.
--
--   **Formalization Note.** Companion file of `FiniteFields_Etale_HenselianEtaleEquivalence_Equivalence`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them. The intermediate steps are `private`.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 11.6 (tag 09XI), equivalence of (1), (2) and Gabber's criterion (5), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.JacobsonSpace
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.QuasiFinite
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Theorems.hex_87.hex_d1.Thm_WeilConjectures_Etale_existsIntegralClosureComponentOfQuotientSection
import Definitions.hex_63.hex_d1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_EquivalenceHeavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # For a henselian pair $(A,I)$ and étale $B$, $\operatorname{Hom}_A(B,A)\to\operatorname{Hom}_A(B,A/I)$ is bijective -/

open private WeilConjectures.Etale.algebraMap_injective_of_etale_surjective_quotientSection WeilConjectures.Etale.algebraMap_surjective_of_finite_quotientSection WeilConjectures.Etale.etaleHomLiftUnique WeilConjectures.Etale.existsFiniteIntegralClosureSubalgebraAway WeilConjectures.Etale.existsSelectedIdempotentOfGabberPolynomial WeilConjectures.Etale.exists_pow_mul_mem_of_awayMap_bijective WeilConjectures.Etale.quotientBaseChangeSection WeilConjectures.Etale.quotientBaseChangeSection_exists_kernelIdempotent WeilConjectures.Etale.quotientBaseChangeSection_surjective WeilConjectures.Etale.selectedAwaySection WeilConjectures.Etale.selectedAwaySection_comp WeilConjectures.Etale.selectedAway_finite WeilConjectures.Etale.selectedIdempotent_mapsToOne from Definitions.hex_99.hex_20.Def_FiniteFields_Etale_HenselianEtaleEquivalence_Equivalence
open private WeilConjectures.Etale.exists_scalar_selected_difference_mem WeilConjectures.Etale.selectedAwaySection_ker_eq from Definitions.hex_63.hex_d1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_EquivalenceHeavy1

noncomputable section

open CategoryTheory CategoryTheory.Limits Polynomial Set Topology
open scoped TensorProduct

namespace WeilConjectures.Etale
open private algebraMap_injective_of_etale_surjective_quotientSection algebraMap_surjective_of_finite_quotientSection etaleHomLiftUnique existsFiniteIntegralClosureSubalgebraAway existsSelectedIdempotentOfGabberPolynomial exists_pow_mul_mem_of_awayMap_bijective quotientBaseChangeSection quotientBaseChangeSection_exists_kernelIdempotent quotientBaseChangeSection_surjective selectedAwaySection selectedAwaySection_comp selectedAway_finite selectedIdempotent_mapsToOne from Definitions.hex_99.hex_20.Def_FiniteFields_Etale_HenselianEtaleEquivalence_Equivalence
open private exists_scalar_selected_difference_mem selectedAwaySection_ker_eq from Definitions.hex_63.hex_d1.Def_FiniteFields_Etale_HenselianEtaleEquivalence_EquivalenceHeavy1

universe u

variable {A : Type u} [CommRing A]

private theorem existsIntegralClosureComponentPowerRelation
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (I : Ideal A) (h₀ : B →ₐ[A] A ⧸ I) :
    ∃ g : integralClosure A B,
      Algebra.TensorProduct.includeRight g.1 =
        1 - Classical.choose (quotientBaseChangeSection_exists_kernelIdempotent I h₀) ∧
      Function.Bijective
        (Localization.awayMap (integralClosure A B).val.toRingHom g) ∧
      ∃ n : ℕ, g ^ n * (g - 1) ∈
        I.map (algebraMap A (integralClosure A B)) := by
  let C := integralClosure A B
  let e : (A ⧸ I) ⊗[A] B :=
    Classical.choose (quotientBaseChangeSection_exists_kernelIdempotent I h₀)
  have he : IsIdempotentElem e :=
    (Classical.choose_spec (quotientBaseChangeSection_exists_kernelIdempotent I h₀)).1
  have hker : RingHom.ker (quotientBaseChangeSection I h₀).toRingHom =
      ((A ⧸ I) ⊗[A] B) ∙ e :=
    (Classical.choose_spec (quotientBaseChangeSection_exists_kernelIdempotent I h₀)).2
  obtain ⟨g, hg, haway⟩ := existsIntegralClosureComponentOfQuotientSection
    I (quotientBaseChangeSection I h₀)
      (quotientBaseChangeSection_surjective I h₀) e he hker
  refine ⟨g, hg, haway, ?_⟩
  let x : C := g * (g - 1)
  have hxTensor :
      (Algebra.TensorProduct.includeRight : B →ₐ[A] (A ⧸ I) ⊗[A] B) (x.1 : B) = 0 := by
    let q : B →ₐ[A] (A ⧸ I) ⊗[A] B := Algebra.TensorProduct.includeRight
    calc
      (Algebra.TensorProduct.includeRight : B →ₐ[A] (A ⧸ I) ⊗[A] B) (x.1 : B) =
          q g.1 * (q g.1 - 1) := by
            change q (g.1 * (g.1 - 1)) = q g.1 * (q g.1 - 1)
            rw [map_mul, map_sub, map_one]
      _ = (1 - e) * ((1 - e) - 1) := by rw [hg]
      _ = 0 := by
        have horth : (1 - e) * e = 0 := by
          rw [sub_mul, he.eq, one_mul, sub_self]
        calc
          (1 - e) * ((1 - e) - 1) = -((1 - e) * e) := by ring
          _ = 0 := by rw [horth, neg_zero]
  have hxB : (x.1 : B) ∈ I.map (algebraMap A B) := by
    rw [← quotientTensorIncludeRight_ker I, RingHom.mem_ker]
    exact hxTensor
  let LC := Localization.Away g
  let LB := Localization.Away ((C.val : C →ₐ[A] B) g)
  letI : IsScalarTower A C LC := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let away : LC →ₐ[A] LB := Localization.awayMapₐ C.val g
  let E : LC ≃ₐ[A] LB := AlgEquiv.ofBijective away haway
  have hxLB : algebraMap B LB (x.1 : B) ∈
      I.map (algebraMap A LB) := by
    have hmap : I.map (algebraMap A LB) =
        (I.map (algebraMap A B)).map (algebraMap B LB) := by
      rw [Ideal.map_map]
      congr 1
    rw [hmap]
    exact Ideal.mem_map_of_mem (algebraMap B LB) hxB
  have hawayx : E (algebraMap C LC x) = algebraMap B LB (x.1 : B) := by
    change away (algebraMap C LC x) = algebraMap B LB (C.val x)
    exact IsLocalization.map_eq (Q := LB)
      (show Submonoid.powers g ≤
          (Submonoid.powers ((C.val : C →ₐ[A] B) g)).comap C.val by
        exact Submonoid.powers_le.mpr ⟨1, by simp⟩) x
  have hmapIdeal : Ideal.map E.toRingHom
        (I.map (algebraMap A LC)) = I.map (algebraMap A LB) := by
    rw [Ideal.map_map]
    congr 1
    ext a
    exact E.commutes a
  have hxLC : algebraMap C LC x ∈ I.map (algebraMap A LC) := by
    have hEmem : E (algebraMap C LC x) ∈
        Ideal.map E.toRingHom (I.map (algebraMap A LC)) := by
      rw [hmapIdeal, hawayx]
      exact hxLB
    obtain ⟨y, hy, hyE⟩ :=
      (Ideal.mem_map_iff_of_surjective E.toRingHom E.surjective).mp hEmem
    have hyx : y = algebraMap C LC x := E.injective hyE
    exact hyx ▸ hy
  obtain ⟨m, hm, hmx⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers g) LC (I.map (algebraMap A C)) x).mp (by
        have hEq : (I.map (algebraMap A C)).map (algebraMap C LC) =
            I.map (algebraMap A LC) := by
          rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A C LC]
        rw [hEq]
        exact hxLC)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff m g).mp hm
  refine ⟨n + 1, ?_⟩
  rw [← hn] at hmx
  change g ^ (n + 1) * (g - 1) ∈ I.map (algebraMap A C)
  convert hmx using 1
  simp [x, pow_succ, mul_assoc]

private theorem existsFiniteGabberApproximation
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (I : Ideal A) (h₀ : B →ₐ[A] A ⧸ I) :
    ∃ (S : Subalgebra A (integralClosure A B)) (_ : Module.Finite A S)
      (g : S) (n : ℕ),
      g ^ n * (g - 1) ∈ I.map (algebraMap A S) ∧
      Algebra.TensorProduct.includeRight
          (((integralClosure A B).val.comp S.val) g) =
        1 - Classical.choose (quotientBaseChangeSection_exists_kernelIdempotent I h₀) ∧
      Function.Bijective
        (Localization.awayMap
          ((integralClosure A B).val.comp S.val).toRingHom g) := by
  classical
  let C := integralClosure A B
  obtain ⟨g, _hg, haway, n, hrel⟩ :=
    existsIntegralClosureComponentPowerRelation I h₀
  let x : C := g ^ n * (g - 1)
  have hx : x ∈ I.map (algebraMap A C) := hrel
  have himage : (algebraMap A C '' (I : Set A)) =
      Set.range (fun a : I ↦ algebraMap A C a.1) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, a.2, rfl⟩
  change x ∈ Ideal.span (algebraMap A C '' (I : Set A)) at hx
  rw [himage] at hx
  obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let extra : Set C := (l.support.image l : Finset C)
  have hextra : extra.Finite := (l.support.image l).finite_toSet
  obtain ⟨S, instS, hextraS, gs, hgs, hawayS⟩ :=
    existsFiniteIntegralClosureSubalgebraAway g extra hextra haway
  letI : Module.Finite A S := instS
  let coeff : I → S := fun a ↦
    if ha : a ∈ l.support then
      ⟨l a, hextraS (by
        change l a ∈ (l.support.image l : Finset C)
        exact Finset.mem_image.mpr ⟨a, ha, rfl⟩)⟩
    else 0
  let z : S := ∑ a ∈ l.support, coeff a * algebraMap A S a.1
  have hzmem : z ∈ I.map (algebraMap A S) := by
    apply Ideal.sum_mem
    intro a ha
    exact Ideal.mul_mem_left (I.map (algebraMap A S)) (coeff a)
      (Ideal.mem_map_of_mem (algebraMap A S) a.2)
  have hzval : S.val z = x := by
    change S.val (∑ a ∈ l.support, coeff a * algebraMap A S a.1) = x
    rw [map_sum]
    simp only [map_mul]
    rw [← hl]
    change (∑ a ∈ l.support,
      S.val (coeff a) * S.val (algebraMap A S a.1)) =
        ∑ a ∈ l.support, l a • algebraMap A C a.1
    apply Finset.sum_congr rfl
    intro a ha
    rw [show S.val (coeff a) = l a by
      dsimp only [coeff]
      rw [dif_pos ha]
      rfl]
    rw [S.val.commutes]
    rfl
  let xs : S := gs ^ n * (gs - 1)
  have hxsval : S.val xs = x := by
    change S.val (gs ^ n * (gs - 1)) = g ^ n * (g - 1)
    rw [map_mul, map_pow, map_sub, map_one]
    exact congrArg (fun y : C ↦ y ^ n * (y - 1)) hgs
  have hxsz : xs = z := Subtype.ext (hxsval.trans hzval.symm)
  refine ⟨S, inferInstance, gs, n, ?_, ?_, hawayS⟩
  · rw [show gs ^ n * (gs - 1) = xs from rfl, hxsz]
    exact hzmem
  · change Algebra.TensorProduct.includeRight ((C.val : C →ₐ[A] B) (S.val gs)) = _
    rw [show C.val (S.val gs) = C.val g from congrArg C.val hgs]
    exact _hg

private theorem exists_adapted_selected_generators
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (I : Ideal A) [HenselianRing A I] (h₀ : B →ₐ[A] A ⧸ I) :
    ∃ (S : Subalgebra A (integralClosure A B)) (_ : Module.Finite A S)
      (k : ℕ) (v : Option (Fin k) → S) (g : S),
      Submodule.span A (Set.range v) = ⊤ ∧
      g * v none - v none ∈ I.map (algebraMap A S) ∧
      (∀ i, g * v (some i) ∈ I.map (algebraMap A S)) ∧
      Algebra.TensorProduct.includeRight
          (((integralClosure A B).val.comp S.val) g) =
        1 - Classical.choose (quotientBaseChangeSection_exists_kernelIdempotent I h₀) ∧
      Function.Bijective
        (Localization.awayMap
          ((integralClosure A B).val.comp S.val).toRingHom g) := by
  classical
  obtain ⟨S, instS, g₀, n, hrel, hg₀, haway₀⟩ :=
    existsFiniteGabberApproximation I h₀
  letI : Module.Finite A S := instS
  let F : S →ₐ[A] B := (integralClosure A B).val.comp S.val
  obtain ⟨k, t, ht⟩ := Module.Finite.exists_fin (R := A) (M := S)
  have hscalar (i : Fin k) : ∃ a : A,
      F (g₀ * (t i - algebraMap A S a)) ∈ I.map (algebraMap A B) :=
    exists_scalar_selected_difference_mem I h₀ F g₀ (t i) hg₀
  choose a ha using hscalar
  have hdenom (i : Fin k) : ∃ m : ℕ,
      g₀ ^ m * (g₀ * (t i - algebraMap A S (a i))) ∈
        I.map (algebraMap A S) :=
    exists_pow_mul_mem_of_awayMap_bijective I F g₀
      (g₀ * (t i - algebraMap A S (a i))) haway₀ (ha i)
  choose m hm using hdenom
  let N : ℕ := n + 1 + ∑ i : Fin k, (m i + 1)
  have hNpos : 0 < N := by simp [N]
  have hnN : n ≤ N := by dsimp only [N]; omega
  have hmN (i : Fin k) : m i + 1 ≤ N := by
    have hle : m i + 1 ≤ ∑ j : Fin k, (m j + 1) :=
      by
        exact Finset.single_le_sum (s := Finset.univ)
          (f := fun j : Fin k ↦ m j + 1)
          (fun j _ ↦ Nat.zero_le (m j + 1)) (Finset.mem_univ i)
    dsimp only [N]
    omega
  let g : S := g₀ ^ N
  have hrelN : g₀ ^ N * (g₀ - 1) ∈ I.map (algebraMap A S) := by
    have hmul := (I.map (algebraMap A S)).mul_mem_left (g₀ ^ (N - n)) hrel
    convert hmul using 1
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hnN]
  have hselected (i : Fin k) :
      g * t i - algebraMap A S (a i) * g ∈ I.map (algebraMap A S) := by
    have hbase : g₀ ^ (m i + 1) * (t i - algebraMap A S (a i)) ∈
        I.map (algebraMap A S) := by
      simpa [pow_succ, mul_assoc] using hm i
    have hmul := (I.map (algebraMap A S)).mul_mem_left
      (g₀ ^ (N - (m i + 1))) hbase
    have hpow : g₀ ^ (N - (m i + 1)) * g₀ ^ (m i + 1) = g₀ ^ N := by
      rw [← pow_add, Nat.sub_add_cancel (hmN i)]
    change g₀ ^ N * t i - algebraMap A S (a i) * g₀ ^ N ∈ _
    have heq : g₀ ^ N * t i - algebraMap A S (a i) * g₀ ^ N =
        g₀ ^ (N - (m i + 1)) *
          (g₀ ^ (m i + 1) * (t i - algebraMap A S (a i))) := by
      calc
        _ = g₀ ^ N * (t i - algebraMap A S (a i)) := by ring
        _ = (g₀ ^ (N - (m i + 1)) * g₀ ^ (m i + 1)) *
            (t i - algebraMap A S (a i)) := by rw [hpow]
        _ = _ := by ring
    rw [heq]
    exact hmul
  let v : Option (Fin k) → S
    | none => g
    | some i => (1 - g) * t i
  let V : Submodule A S := Submodule.span A (Set.range v)
  have hgV : g ∈ V := Submodule.subset_span ⟨none, rfl⟩
  have hcompV (i : Fin k) : (1 - g) * t i ∈ V :=
    Submodule.subset_span ⟨some i, rfl⟩
  have hgen_le : Submodule.span A (Set.range t) ≤
      V ⊔ I • (⊤ : Submodule A S) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    have hfirst : algebraMap A S (a i) * g ∈ V := by
      rw [← Algebra.smul_def]
      exact V.smul_mem (a i) hgV
    have hres : g * t i - algebraMap A S (a i) * g ∈ I • (⊤ : Submodule A S) := by
      rw [Ideal.smul_top_eq_map]
      exact hselected i
    have hid : t i = algebraMap A S (a i) * g + (1 - g) * t i +
        (g * t i - algebraMap A S (a i) * g) := by ring
    rw [hid]
    have hsum : algebraMap A S (a i) * g + (1 - g) * t i ∈ V :=
      V.add_mem hfirst (hcompV i)
    apply (V ⊔ I • (⊤ : Submodule A S)).add_mem
    · exact (show V ≤ V ⊔ I • (⊤ : Submodule A S) from le_sup_left) hsum
    · exact (show I • (⊤ : Submodule A S) ≤ V ⊔ I • ⊤ from le_sup_right) hres
  have htop_le : (⊤ : Submodule A S) ≤ V ⊔ I • ⊤ := by
    exact ht ▸ hgen_le
  have hVtop : V = ⊤ := by
    apply top_unique
    exact Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      HenselianRing.jac htop_le
  have hidem : g * g - g ∈ I.map (algebraMap A S) := by
    let qsum : S := ∑ i ∈ Finset.range N, g₀ ^ i
    have hgeom : qsum * (g₀ - 1) = g₀ ^ N - 1 := geom_sum_mul g₀ N
    have hmul := (I.map (algebraMap A S)).mul_mem_left qsum hrelN
    change g₀ ^ N * g₀ ^ N - g₀ ^ N ∈ _
    have heq : g₀ ^ N * g₀ ^ N - g₀ ^ N =
        qsum * (g₀ ^ N * (g₀ - 1)) := by
      calc
        _ = g₀ ^ N * (g₀ ^ N - 1) := by ring
        _ = qsum * (g₀ ^ N * (g₀ - 1)) := by rw [← hgeom]; ring
    rw [heq]
    exact hmul
  have hzero (i : Fin k) : g * v (some i) ∈ I.map (algebraMap A S) := by
    have hmul := (I.map (algebraMap A S)).mul_mem_left (t i) hidem
    change g * ((1 - g) * t i) ∈ _
    convert (I.map (algebraMap A S)).neg_mem hmul using 1
    ring
  have hg : Algebra.TensorProduct.includeRight (F g) =
      1 - Classical.choose (quotientBaseChangeSection_exists_kernelIdempotent I h₀) := by
    let e : (A ⧸ I) ⊗[A] B :=
      Classical.choose (quotientBaseChangeSection_exists_kernelIdempotent I h₀)
    have he : IsIdempotentElem e :=
      (Classical.choose_spec (quotientBaseChangeSection_exists_kernelIdempotent I h₀)).1
    have hg₀' : Algebra.TensorProduct.includeRight (F g₀) = 1 - e := hg₀
    change Algebra.TensorProduct.includeRight (F (g₀ ^ N)) = 1 - e
    calc
      _ = (Algebra.TensorProduct.includeRight (F g₀)) ^ N := by rw [map_pow, map_pow]
      _ = (1 - e) ^ N := by rw [hg₀']
      _ = 1 - e := he.one_sub.pow_eq hNpos.ne'
  have haway : Function.Bijective (Localization.awayMap F.toRingHom g) := by
    apply Localization.awayMap_bijective_of_dvd F.toRingHom (dvd_pow_self g₀ hNpos.ne')
    exact haway₀
  exact ⟨S, inferInstance, k, v, g, hVtop, hidem, hzero, hg, haway⟩

private theorem exists_gabberPolynomial
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (I : Ideal A) [HenselianRing A I] (h₀ : B →ₐ[A] A ⧸ I) :
    ∃ (S : Subalgebra A (integralClosure A B)) (_ : Module.Finite A S)
      (g : S) (p : A[X]) (k : ℕ),
      p.Monic ∧ aeval g p = 0 ∧
      p.map (Ideal.Quotient.mk I) = (X - 1) * X ^ k ∧
      Algebra.TensorProduct.includeRight
          (((integralClosure A B).val.comp S.val) g) =
        1 - Classical.choose (quotientBaseChangeSection_exists_kernelIdempotent I h₀) ∧
      Function.Bijective
        (Localization.awayMap
          ((integralClosure A B).val.comp S.val).toRingHom g) := by
  classical
  obtain ⟨S, instS, k, v, g, hv, hnone, hsome, hg, haway⟩ :=
    exists_adapted_selected_generators I h₀
  letI : Module.Finite A S := instS
  let ι := Option (Fin k)
  let d : ι → A
    | none => 1
    | some _ => 0
  let mulG : Module.End A S := Algebra.lmul A S g
  let residual : ι → S := fun j ↦ mulG (v j) - d j • v j
  have hresidual (j : ι) : residual j ∈ I • (⊤ : Submodule A S) := by
    rw [Ideal.smul_top_eq_map]
    cases j with
    | none =>
        simpa [residual, mulG, d, Algebra.lmul] using hnone
    | some i =>
        simpa [residual, mulG, d, Algebra.lmul] using hsome i
  have hrange (j : ι) : residual j ∈
      LinearMap.range (Ideal.finsuppTotal ι S I v) := by
    rw [Ideal.range_finsuppTotal, hv]
    exact hresidual j
  choose c hc using hrange
  let E : Matrix ι ι A := fun i j ↦ (c j i : A)
  let M : Matrix ι ι A := Matrix.diagonal d + E
  have hE (i j : ι) : E i j ∈ I := (c j i).2
  have hrep : M.Represents v mulG := by
    rw [Matrix.represents_iff']
    intro j
    have hcj : ∑ i : ι, (c j i : A) • v i = residual j := by
      rw [← Ideal.finsuppTotal_apply_eq_of_fintype]
      exact hc j
    have hdiag : ∑ i : ι, (Matrix.diagonal d) i j • v i = d j • v j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj]
      · simp
    calc
      ∑ i : ι, M i j • v i =
          (∑ i : ι, (Matrix.diagonal d) i j • v i) +
            ∑ i : ι, E i j • v i := by
              simp only [M, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
      _ = d j • v j + residual j := by
        rw [hcj, hdiag]
      _ = mulG (v j) := by simp [residual]
  let MR : Matrix.isRepresentation A v := ⟨M, mulG, hrep⟩
  let p : A[X] := M.charpoly
  have hpRootEnd : aeval mulG p = 0 := by
    have hMend : Matrix.isRepresentation.toEnd A v hv MR = mulG :=
      Matrix.isRepresentation.eq_toEnd_of_represents A v hv MR hrep
    rw [← hMend]
    rw [Polynomial.aeval_algHom_apply,
      ← map_zero (Matrix.isRepresentation.toEnd A v hv)]
    congr 1
    ext1
    rw [Polynomial.aeval_subalgebra_coe, Matrix.aeval_self_charpoly,
      Subalgebra.coe_zero]
  have hpRoot : aeval g p = 0 := by
    have h := LinearMap.congr_fun hpRootEnd 1
    have heval := Polynomial.aeval_algHom_apply (Algebra.lmul A S) g p
    calc
      aeval g p = ((Algebra.lmul A S) (aeval g p)) 1 := by
        simp [Algebra.lmul]
      _ = (aeval ((Algebra.lmul A S) g) p) 1 := by
        exact congrArg (fun f : Module.End A S ↦ f 1) heval.symm
      _ = 0 := by simpa [mulG] using h
  have hMmap : M.map (Ideal.Quotient.mk I) =
      Matrix.diagonal (fun j ↦ Ideal.Quotient.mk I (d j)) := by
    ext i j
    simp only [M, Matrix.map_apply, Matrix.add_apply, map_add,
      Matrix.diagonal_apply]
    have hEz : Ideal.Quotient.mk I (E i j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hE i j)
    rw [hEz, add_zero]
    split <;> rfl
  have hpMap : p.map (Ideal.Quotient.mk I) = (X - 1) * X ^ k := by
    rw [← Matrix.charpoly_map, hMmap, Matrix.charpoly_diagonal]
    rw [Fintype.prod_option]
    simp [d]
  exact ⟨S, inferInstance, g, p, k, M.charpoly_monic, hpRoot, hpMap, hg, haway⟩

private theorem existsEtaleHomLift
    (I : Ideal A) [HenselianRing A I]
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (h₀ : B →ₐ[A] A ⧸ I) :
    ∃ h : B →ₐ[A] A, (Ideal.Quotient.mkₐ A I).comp h = h₀ := by
  classical
  obtain ⟨S, instS, g, p, k, hpMonic, hpRoot, hpMap, hg, haway⟩ :=
    exists_gabberPolynomial I h₀
  letI : Module.Finite A S := instS
  let F : S →ₐ[A] B := (integralClosure A B).val.comp S.val
  obtain ⟨ε, hεidem, hεtensor, hgε⟩ :=
    existsSelectedIdempotentOfGabberPolynomial I h₀ S g p k
      hpMonic hpRoot hpMap hg
  let eB : B := F ε
  have heBidem : IsIdempotentElem eB := hεidem.map F
  have hawayε : Function.Bijective (Localization.awayMap F.toRingHom ε) :=
    Localization.awayMap_bijective_of_dvd F.toRingHom hgε haway
  let C := Localization.Away eB
  letI : Module.Finite A C := selectedAway_finite S ε hεidem hawayε
  let hC : C →ₐ[A] A ⧸ I := selectedAwaySection I h₀ eB
    (selectedIdempotent_mapsToOne I h₀ eB hεtensor)
  have hker : RingHom.ker hC.toRingHom = I.map (algebraMap A C) :=
    selectedAwaySection_ker_eq I h₀ eB heBidem hεtensor
  have hsurj : Function.Surjective (algebraMap A C) :=
    algebraMap_surjective_of_finite_quotientSection I hC hker
  have hinj : Function.Injective (algebraMap A C) :=
    algebraMap_injective_of_etale_surjective_quotientSection I hC hsurj
  let E : A ≃ₐ[A] C := AlgEquiv.ofBijective (Algebra.ofId A C) ⟨hinj, hsurj⟩
  let h : B →ₐ[A] A :=
    E.symm.toAlgHom.comp (IsScalarTower.toAlgHom A B C)
  refine ⟨h, ?_⟩
  apply AlgHom.ext
  intro b
  change Ideal.Quotient.mk I (E.symm (algebraMap B C b)) = h₀ b
  calc
    Ideal.Quotient.mk I (E.symm (algebraMap B C b)) =
        hC (E (E.symm (algebraMap B C b))) := by
          symm
          change hC (algebraMap A C (E.symm (algebraMap B C b))) =
            Ideal.Quotient.mk I (E.symm (algebraMap B C b))
          exact hC.commutes (E.symm (algebraMap B C b))
    _ = hC (algebraMap B C b) := by rw [E.apply_symm_apply]
    _ = h₀ b := by
      exact DFunLike.congr_fun (selectedAwaySection_comp I h₀ eB
        (selectedIdempotent_mapsToOne I h₀ eB hεtensor)) b

/-- For a henselian pair `(A, I)` and an étale `A`-algebra `B`, reduction modulo `I` is a bijection from `A`-algebra maps `B → A` to `A`-algebra maps `B → A ⧸ I`. -/
noncomputable def henselianEtaleHomEquiv
    (I : Ideal A) [HenselianRing A I]
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.Etale A B] :
    (B →ₐ[A] A) ≃ (B →ₐ[A] A ⧸ I) where
  toFun h := (Ideal.Quotient.mkₐ A I).comp h
  invFun h₀ := Classical.choose (existsEtaleHomLift I h₀)
  left_inv h :=
    etaleHomLiftUnique I _ h
      (Classical.choose_spec
        (existsEtaleHomLift I ((Ideal.Quotient.mkₐ A I).comp h)))
  right_inv h₀ := Classical.choose_spec (existsEtaleHomLift I h₀)

end WeilConjectures.Etale


