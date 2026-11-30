-- Prove2me | Definitions.hex_2b.hex_56.Def_OAICartierChart
-- name    : OAICartierChart
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T14:03:42.670052+00:00
-- url     : https://prove2.me/theorems/2b56c94d-2645-52ef-9852-dc6608d2a4d1
-- title:
--   Closed étale charts, formal expansions and weighted monomial valuations on their fraction fields (OpenAI's Cartier-sections challenge, family 066)
-- statement:
--   The definitions that the statement `OAI.CartierSections.isCompact_closedChartFieldRetraction_cone` uses, with the lemmas and instances those definitions need, cut from OpenAI's modules `OAI.AlgebraicGeometry.CartierSections.*` (InfinitesimalCharts, ChartCompletion, ClosedCharts, FormalValuation, ExpansionValuation, ChartRetraction, FractionValuation, FieldRetraction, ConeTopology) and the challenge file; lemmas no definition uses are left out. The code is OpenAI's, unchanged except that `import Mathlib` is replaced by the Mathlib modules OpenAI's files import and three uses of the newer core names `ite_eq_left` / `ite_eq_right` are written `if_pos` / `if_neg`.
--
--   **Formal charts.** An algebra map $R \to A$ induces a map from the adic completion of $R$ along an ideal $I$ to that of $A$ along $I A$ (`chartCompletionMap`), an isomorphism when $A$ is formally étale over $R$ and $R/I \to A/IA$ is bijective (`chartCompletionEquiv`); for the localization $R$ of $k[x_\sigma]$ at the origin and a local, formally unramified, essentially finite type $R$-algebra $A$ that is formally étale over $k[x_\sigma]$, `closedChartEquiv` identifies $k[[x_\sigma]]$ with the completion of $A$ at its maximal ideal, and `closedChartExpansion` is the resulting $k$-algebra map $A \to k[[x_\sigma]]$, sending the image of $X_i$ to $x_i$.
--
--   **Weighted monomial valuations.** For $w \in \mathbb R_{\ge 0}^{\sigma}$, `FormalMonomial.value w f` is the infimum of $\sum_i w_i d_i$ over the exponents $d$ with a nonzero coefficient in $f \in k[[x_\sigma]]$, and `FormalMonomial.valuation w` is this function as an additive valuation with values in $[0,\infty]$. `expansionValuation` pulls it back along a formal expansion, and `closedChartRetraction w` is the pull-back along `closedChartExpansion`.
--
--   **Extension to the fraction field.** `nonnegToExtendedReal` embeds $[0,\infty]$ in $\mathbb R \cup \{\infty\}$, `realLocalValuation` re-reads a valuation through it, and `fractionValuation` extends a valuation finite on nonzero elements of a domain to its fraction field. `closedChartFieldRetraction w` is `closedChartRetraction w` so extended to the fraction field $K$ of $A$.
--
--   **Normalized weights.** `normalizedWeights a` is $\{w \in \mathbb R_{\ge 0}^{\sigma} : \sum_i a_i w_i = 1\}$. The local instances `polynomialOrigin_isMaximal_field` and `polynomialOrigin_isMaximal_topology` say that the origin ideal of $k[x_\sigma]$ is maximal; the statement activates the second.
--
--   Source: OpenAI's openai/math, result family 066, modules under `lean/OAI/AlgebraicGeometry/CartierSections/` and `lean/ComparatorChallenges/CartierChartCompactnessSupport.lean` at commit 3344da5; accompanying preprint OpenAI, "Uniform Cartier sections for Fano type contractions" (September 25, 2026), [PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026.pdf).
-- source:
--   OpenAI, "Uniform Cartier sections for Fano type contractions" (preprint, September 25, 2026), https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026/Uniform-Cartier-sections-for-Fano-type-contractions-September-25-2026.pdf; openai/math (https://github.com/openai/math), result family 066, comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CartierChartCompactnessSupport.lean, Apache License 2.0

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.PWO
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.AtPrime.Extension
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.Tactic
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.WithTop


section
-- module Solutions.OAICartierCC.CartierSections_InfinitesimalCharts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Infinitesimal neighbourhoods in formally étale charts

Formal smoothness and formal unramifiedness give compatible isomorphisms on the
quotients by powers of an ideal whenever the residue map is an isomorphism.
-/

namespace CartierSections

/-- The multiplication action of a commutative ring on itself forms a scalar tower. -/
theorem scalarTower_self {R : Type*} [CommRing R] : IsScalarTower R R R :=
  IsScalarTower.right

attribute [local instance 10001] scalarTower_self

section NilpotentLifting
variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
  [Algebra R A] [Algebra R S]

/-- The image of an ideal modulo a power of itself is nilpotent. -/
theorem quotient_reduction_nilpotent (I : Ideal S) (n : ℕ) :
    IsNilpotent (I.map (Ideal.Quotient.mkₐ R (I^n))) := by
  refine ⟨n, ?_⟩
  rw [← Ideal.map_pow]
  exact Ideal.map_quotient_self _

/-- Formal smoothness lifts a residue map to every finite infinitesimal
neighbourhood. -/
theorem formally_smooth_lift_to_power [Algebra.FormallySmooth R A]
    (I : Ideal S) {n : ℕ} (hn : 0 < n) (f : A →ₐ[R] S ⧸ I) :
    ∃ g : A →ₐ[R] S ⧸ I^n,
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne')).comp g = f := by
  let e := DoubleQuot.quotQuotEquivQuotOfLEₐ R (Ideal.pow_le_self (I := I) hn.ne')
  let g := Algebra.FormallySmooth.lift _ (quotient_reduction_nilpotent (R := R) I n)
    (e.symm.toAlgHom.comp f)
  refine ⟨g, ?_⟩
  rw [← DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ R]
  rw [AlgHom.comp_assoc, Algebra.FormallySmooth.comp_lift]
  ext a
  exact e.apply_symm_apply (f a)

/-- Formal unramifiedness gives uniqueness of lifts of a residue map. -/
theorem formally_unramified_unique_to_power [Algebra.FormallyUnramified R A]
    (I : Ideal S) {n : ℕ} (hn : 0 < n) (f g : A →ₐ[R] S ⧸ I^n)
    (h : (Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne')).comp f =
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne')).comp g) : f = g := by
  apply Algebra.FormallyUnramified.lift_unique
    (I.map (Ideal.Quotient.mkₐ R (I^n))) (quotient_reduction_nilpotent (R := R) I n)
  ext a
  apply (DoubleQuot.quotQuotEquivQuotOfLEₐ R (Ideal.pow_le_self (I := I) hn.ne')).injective
  have he := DoubleQuot.quotQuotEquivQuotOfLEₐ_comp_mkₐ R
    (Ideal.pow_le_self (I := I) hn.ne')
  exact (AlgHom.congr_fun he (f a)).trans
    ((AlgHom.congr_fun h a).trans (AlgHom.congr_fun he (g a)).symm)
end NilpotentLifting

section QuotientIsomorphism
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The map on each infinitesimal neighbourhood induced by the algebra map. -/
def quotientPowerMap (I : Ideal R) (n : ℕ) :
    R ⧸ I^n →ₐ[R] A ⧸ (I.map (algebraMap R A))^n :=
  Ideal.quotientMapₐ _ (Algebra.ofId R A) (by
    rw [← Ideal.map_pow]
    exact Ideal.le_comap_map)

@[simp] theorem quotientPowerMap_mk (I : Ideal R) (n : ℕ) (r : R) :
    quotientPowerMap (A := A) I n (Ideal.Quotient.mk (I^n) r) =
      Ideal.Quotient.mk ((I.map (algebraMap R A))^n) (algebraMap R A r) := rfl

@[simp] theorem quotientPowerMap_algebraMap (I : Ideal R) (n : ℕ) (r : R) :
    quotientPowerMap (A := A) I n (algebraMap R (R ⧸ I^n) r) =
      algebraMap R (A ⧸ (I.map (algebraMap R A))^n) r := by
  exact (quotientPowerMap (A := A) I n).commutes r

theorem quotientPowerMap_factor (I : Ideal R) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := I.map (algebraMap R A)) h)).comp
        (quotientPowerMap I n) =
      (quotientPowerMap I m).comp (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := I) h)) := by
  ext r
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  rfl

def quotientBaseMap (I : Ideal R) : R ⧸ I →ₐ[R] A ⧸ I.map (algebraMap R A) :=
  Ideal.quotientMapₐ _ (Algebra.ofId R A) Ideal.le_comap_map

/-- A formally étale map which is an isomorphism modulo I is an
isomorphism modulo every power of I. -/
theorem etale_quotient_power_bijective [Algebra.FormallyEtale R A]
    (I : Ideal R) (hI : Function.Bijective (quotientBaseMap (A := A) I)) (n : ℕ) :
    Function.Bijective (quotientPowerMap (A := A) I n) := by
  classical
  by_cases hn : n = 0
  · subst n
    have : Subsingleton (R ⧸ I^0) := by simp only [pow_zero, Ideal.one_eq_top]; infer_instance
    have : Subsingleton (A ⧸ (I.map (algebraMap R A))^0) := by
      simp only [pow_zero, Ideal.one_eq_top]; infer_instance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨0, Subsingleton.elim _ _⟩⟩
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  let J := I.map (algebraMap R A)
  let φ₀ : R ⧸ I →ₐ[R] A ⧸ J :=
    Ideal.quotientMapₐ J (Algebra.ofId R A) Ideal.le_comap_map
  have hφ₀ : Function.Bijective φ₀ := hI
  let e := AlgEquiv.ofBijective φ₀ hφ₀
  let f : A →ₐ[R] R ⧸ I := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ R J)
  obtain ⟨g, hg⟩ := formally_smooth_lift_to_power I hn' f
  have hkill : J^n ≤ RingHom.ker g := by
    dsimp [J]
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap]
    intro r hr
    change g (algebraMap R A r) = 0
    rw [g.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr
  let q : A ⧸ J^n →ₐ[R] R ⧸ I^n := Ideal.Quotient.liftₐ (J^n) g
    (fun a ha => hkill ha)
  have hleft : Function.LeftInverse q (quotientPowerMap (A := A) I n) := by
    intro r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact g.commutes r
  have heq : (quotientPowerMap (A := A) I n).comp g = Ideal.Quotient.mkₐ R (J^n) := by
    apply formally_unramified_unique_to_power J hn'
    have hfactor :
        (Ideal.Quotient.factorₐ R (Ideal.pow_le_self (I := J) hn)).comp
            (quotientPowerMap (A := A) I n) =
          φ₀.comp (Ideal.Quotient.factorₐ R (Ideal.pow_le_self (I := I) hn)) := by
      ext r
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      rfl
    rw [← AlgHom.comp_assoc, hfactor, AlgHom.comp_assoc, hg]
    ext a
    exact e.apply_symm_apply (Ideal.Quotient.mk J a)
  have hright : Function.RightInverse q (quotientPowerMap (A := A) I n) := by
    intro a
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact AlgHom.congr_fun heq a
  exact ⟨hleft.injective, hright.surjective⟩
end QuotientIsomorphism
end CartierSections

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_ChartCompletion
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Completion coordinates for étale charts

Compatible infinitesimal isomorphisms identify an étale chart completion with a
power-series ring. Expansion through a Noetherian local completion is faithfully flat.
-/

namespace CartierSections

attribute [local instance 10001] scalarTower_self
section CompletionIsomorphism
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Evaluation of an adic completion commutes with reduction to a lower ideal power. -/
theorem completion_eval_factor (I : Ideal R) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  have hx := congrArg (Ideal.Quotient.factor (show (I^m • ⊤ : Ideal R) ≤ I^m
    from le_of_eq (Ideal.mul_top _))) (x.property h)
  simpa [AdicCompletion.evalₐ, AdicCompletion.eval,
    AdicCompletion.transitionMap, Submodule.factorPow] using hx

/-- Evaluation on infinitesimal neighbourhoods is compatible with the maps induced
by an algebra map. -/
theorem quotientPowerMap_eval_compatible (I : Ideal R) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ R
      (Ideal.pow_le_pow_right (I := I.map (algebraMap R A)) h)).comp
      ((quotientPowerMap I n).comp (AdicCompletion.evalₐ I n)) =
        (quotientPowerMap I m).comp (AdicCompletion.evalₐ I m) := by
  rw [← AlgHom.comp_assoc, quotientPowerMap_factor I h, AlgHom.comp_assoc]
  congr 1
  ext x
  exact completion_eval_factor I h x

/-- The completion map induced by an algebra map. -/
noncomputable def chartCompletionMap (I : Ideal R) :
    AdicCompletion I R →ₐ[R] AdicCompletion (I.map (algebraMap R A)) A :=
  AdicCompletion.liftAlgHom _
    (fun n => (quotientPowerMap I n).comp (AdicCompletion.evalₐ I n))
    (quotientPowerMap_eval_compatible I)

@[simp] theorem chartCompletionMap_eval (I : Ideal R) (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ (I.map (algebraMap R A)) n (chartCompletionMap I x) =
      quotientPowerMap I n (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftAlgHom _ _ (quotientPowerMap_eval_compatible I) n x

/-- Étale charts with trivial residue extension have the same completion.
This is derived from formal lifting and uniqueness at every order. -/
theorem chartCompletionMap_bijective [Algebra.FormallyEtale R A]
    (I : Ideal R) (hI : Function.Bijective (quotientBaseMap (A := A) I)) :
    Function.Bijective (chartCompletionMap (A := A) I) := by
  classical
  let J := I.map (algebraMap R A)
  let e (n : ℕ) := AlgEquiv.ofBijective (quotientPowerMap (A := A) I n)
    (etale_quotient_power_bijective I hI n)
  let g (n : ℕ) : AdicCompletion J A →ₐ[R] R ⧸ I^n :=
    (e n).symm.toAlgHom.comp ((AdicCompletion.evalₐ J n).restrictScalars R)
  have hg {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)).comp (g n) = g m := by
    ext x
    apply (e m).injective
    change quotientPowerMap I m
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h) ((e n).symm (AdicCompletion.evalₐ J n x))) = _
    have hfac := AlgHom.congr_fun (quotientPowerMap_factor (A := A) I h)
      ((e n).symm (AdicCompletion.evalₐ J n x))
    simp only [AlgHom.comp_apply] at hfac
    rw [← hfac]
    change Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)
      (e n ((e n).symm (AdicCompletion.evalₐ J n x))) = e m ((e m).symm (AdicCompletion.evalₐ J m x))
    rw [(e n).apply_symm_apply, (e m).apply_symm_apply]
    exact completion_eval_factor J h x
  let inv : AdicCompletion J A →ₐ[R] AdicCompletion I R :=
    AdicCompletion.liftAlgHom I g (fun h => hg h)
  have hleft : Function.LeftInverse inv (chartCompletionMap (A := A) I) := by
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.evalₐ_liftAlgHom]
    change (e n).symm (AdicCompletion.evalₐ J n (chartCompletionMap I x)) = _
    rw [chartCompletionMap_eval]
    exact (e n).symm_apply_apply _
  have hright : Function.RightInverse inv (chartCompletionMap (A := A) I) := by
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [chartCompletionMap_eval, AdicCompletion.evalₐ_liftAlgHom]
    exact (e n).apply_symm_apply _
  exact ⟨hleft.injective, hright.surjective⟩

noncomputable def chartCompletionEquiv [Algebra.FormallyEtale R A]
    (I : Ideal R) (hI : Function.Bijective (quotientBaseMap (A := A) I)) :
    AdicCompletion I R ≃ₐ[R] AdicCompletion (I.map (algebraMap R A)) A :=
  AlgEquiv.ofBijective (chartCompletionMap I) (chartCompletionMap_bijective I hI)
end CompletionIsomorphism
/-- Formal coordinates on the completion of an étale polynomial chart. -/
noncomputable def polynomialChartSeriesEquiv
    {σ k A : Type*} [Finite σ] [CommRing k] [CommRing A]
    [Algebra (MvPolynomial σ k) A] [Algebra.FormallyEtale (MvPolynomial σ k) A]
    (hI : Function.Bijective
      (quotientBaseMap (A := A) (MvPolynomial.idealOfVars σ k))) :
    MvPowerSeries σ k ≃ₐ[MvPolynomial σ k]
      AdicCompletion ((MvPolynomial.idealOfVars σ k).map (algebraMap (MvPolynomial σ k) A)) A :=
  (MvPowerSeries.toAdicCompletionAlgEquiv σ k).trans
    (chartCompletionEquiv (MvPolynomial.idealOfVars σ k) hI)

@[simp] theorem polynomialChartSeriesEquiv_coe
    {σ k A : Type*} [Finite σ] [CommRing k] [CommRing A]
    [Algebra (MvPolynomial σ k) A] [Algebra.FormallyEtale (MvPolynomial σ k) A]
    (hI : Function.Bijective
      (quotientBaseMap (A := A) (MvPolynomial.idealOfVars σ k))) (p : MvPolynomial σ k) :
    polynomialChartSeriesEquiv hI (p : MvPowerSeries σ k) =
      algebraMap A _ (algebraMap (MvPolynomial σ k) A p) := by
  exact (polynomialChartSeriesEquiv hI).commutes p
/-- The expansion map attached to an isomorphism with the maximal-ideal completion. -/
noncomputable def completionExpansion
    {A S : Type*} [CommRing A] [IsLocalRing A] [CommRing S]
    (e : S ≃+* AdicCompletion (IsLocalRing.maximalIdeal A) A) : A →+* S :=
  e.symm.toRingHom.comp (algebraMap A _)

/-- Formal expansion through a Noetherian completion is faithfully flat. -/
theorem completionExpansion_faithfullyFlat
    {A S : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing S]
    (e : S ≃+* AdicCompletion (IsLocalRing.maximalIdeal A) A) :
    letI : Algebra A S := (completionExpansion e).toAlgebra
    Module.FaithfullyFlat A S := by
  let : Algebra A S := (completionExpansion e).toAlgebra
  have : Module.FaithfullyFlat A (AdicCompletion (IsLocalRing.maximalIdeal A) A) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let eA : S ≃ₐ[A] AdicCompletion (IsLocalRing.maximalIdeal A) A :=
    { e with commutes' := fun a => e.apply_symm_apply (algebraMap A _ a) }
  exact Module.FaithfullyFlat.of_linearEquiv A _ eA.toLinearEquiv

section ChartExpansion
variable {k A σ : Type*} [CommRing k] [CommRing A] [IsLocalRing A]
  [Algebra k A] [Algebra (MvPolynomial σ k) A] [IsScalarTower k (MvPolynomial σ k) A]

/-- Expansion in completion coordinates as an algebra map over the coefficient ring. -/
noncomputable def chartSeriesExpansion
    (e : MvPowerSeries σ k ≃ₐ[MvPolynomial σ k]
      AdicCompletion (IsLocalRing.maximalIdeal A) A) : A →ₐ[k] MvPowerSeries σ k :=
  (e.symm.restrictScalars k).toAlgHom.comp
    (IsScalarTower.toAlgHom k A (AdicCompletion (IsLocalRing.maximalIdeal A) A))

@[simp] theorem chartSeriesExpansion_toRingHom
    (e : MvPowerSeries σ k ≃ₐ[MvPolynomial σ k]
      AdicCompletion (IsLocalRing.maximalIdeal A) A) :
    (chartSeriesExpansion e).toRingHom = completionExpansion e.toRingEquiv := rfl

@[simp] theorem chartSeriesExpansion_coordinate
    (e : MvPowerSeries σ k ≃ₐ[MvPolynomial σ k]
      AdicCompletion (IsLocalRing.maximalIdeal A) A) (i : σ) :
    chartSeriesExpansion e (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i)) =
      MvPowerSeries.X i := by
  apply e.injective
  change e (e.symm (algebraMap A _ (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i)))) = _
  rw [e.apply_symm_apply]
  have he : e ((MvPolynomial.X i : MvPolynomial σ k) : MvPowerSeries σ k) =
      algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i) := by
    simpa only [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self,
      MvPowerSeries.map_id, RingHom.id_apply] using e.commutes (MvPolynomial.X i)
  simpa only [MvPolynomial.coe_X,
    IsScalarTower.algebraMap_apply (MvPolynomial σ k) A (AdicCompletion (IsLocalRing.maximalIdeal A) A)] using he.symm
end ChartExpansion
end CartierSections

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_ClosedCharts
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Closed étale coordinate charts

Over an algebraically closed coefficient field, a closed unramified chart has no
residue extension, and its coordinate functions generate its maximal ideal.
-/

namespace CartierSections
/-- A local essentially finite type unramified chart over an algebraically closed
residue field induces an isomorphism on residue rings. -/
theorem local_unramified_base_bijective
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [IsLocalRing R] [IsLocalRing A] [IsLocalHom (algebraMap R A)]
    [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]
    [IsAlgClosed (IsLocalRing.ResidueField R)] :
    Function.Bijective (quotientBaseMap (A := A) (IsLocalRing.maximalIdeal R)) := by
  let e := Ideal.quotientEquivAlgOfEq R (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := A))
  have hb : Function.Bijective (e.toAlgHom.comp
      (quotientBaseMap (A := A) (IsLocalRing.maximalIdeal R))) := by
    have he : (e.toAlgHom.comp (quotientBaseMap (A := A) (IsLocalRing.maximalIdeal R))).toRingHom =
        algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField A) := by
      ext a
      rfl
    change Function.Bijective (e.toAlgHom.comp
      (quotientBaseMap (A := A) (IsLocalRing.maximalIdeal R))).toRingHom
    rw [he]
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := IsLocalRing.ResidueField R) (K := IsLocalRing.ResidueField A)
  refine ⟨fun _ _ h => hb.injective (congrArg e h), ?_⟩
  intro a
  obtain ⟨r, hr⟩ := hb.surjective (e a)
  exact ⟨r, e.injective hr⟩

/-- The coordinate-origin ideal is the literal kernel of the constant
coefficient map. -/
theorem idealOfVars_eq_ker_constantCoeff {σ k : Type*} [CommRing k] :
    MvPolynomial.idealOfVars σ k = RingHom.ker (MvPolynomial.constantCoeff (σ := σ) (R := k)) := by
  ext p
  rw [← pow_one (MvPolynomial.idealOfVars σ k), MvPolynomial.mem_pow_idealOfVars_iff']
  change (∀ d : σ →₀ ℕ, Finsupp.degree d < 1 → p.coeff d = 0) ↔ p.coeff 0 = 0
  constructor
  · intro h
    exact h 0 (by simp)
  · intro h d hd
    have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
    simpa [he] using h

noncomputable def polynomialOriginResidueEquiv {σ k : Type*} [CommRing k] :
    MvPolynomial σ k ⧸ MvPolynomial.idealOfVars σ k ≃+* k :=
  (Ideal.quotEquivOfEq (idealOfVars_eq_ker_constantCoeff (σ := σ) (k := k))).trans
    (RingHom.quotientKerEquivOfSurjective (f := MvPolynomial.constantCoeff (σ := σ) (R := k))
      (fun c => ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C σ c⟩))

@[simp] theorem polynomialOriginResidueEquiv_mk {σ k : Type*} [CommRing k]
    (p : MvPolynomial σ k) :
    polynomialOriginResidueEquiv (Ideal.Quotient.mk (MvPolynomial.idealOfVars σ k) p) =
      MvPolynomial.constantCoeff p := rfl

theorem polynomialOrigin_isMaximal {σ k : Type*} [Field k] :
    (MvPolynomial.idealOfVars σ k).IsMaximal := by
  rw [idealOfVars_eq_ker_constantCoeff]
  exact RingHom.ker_isMaximal_of_surjective MvPolynomial.constantCoeff
    (fun c => ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C σ c⟩)

attribute [local instance] polynomialOrigin_isMaximal

section ClosedChart
universe u
variable {σ k R A : Type u} [Field k] [CommRing R] [CommRing A]
  [Algebra (MvPolynomial σ k) R] [Algebra (MvPolynomial σ k) A]
  [Algebra R A] [IsScalarTower (MvPolynomial σ k) R A]
  [IsLocalRing R] [IsLocalRing A]
  [IsLocalization.AtPrime R (MvPolynomial.idealOfVars σ k)]
  [IsLocalHom (algebraMap R A)]
  [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]

include R

/-- Closed étale coordinate functions generate the maximal ideal. -/
theorem closed_chart_maximalIdeal :
    (MvPolynomial.idealOfVars σ k).map (algebraMap (MvPolynomial σ k) A) =
      IsLocalRing.maximalIdeal A := by
  have := polynomialOrigin_isMaximal (σ := σ) (k := k)
  rw [IsScalarTower.algebraMap_eq (MvPolynomial σ k) R A, ← Ideal.map_map,
    IsLocalization.AtPrime.map_eq_maximalIdeal (MvPolynomial.idealOfVars σ k) R,
    Algebra.FormallyUnramified.map_maximalIdeal]

variable [IsAlgClosed k]

/-- The residue premise for the completion equivalence follows from a
closed unramified chart over the algebraically closed coefficient field. -/
theorem closed_chart_base_bijective :
    Function.Bijective (quotientBaseMap (A := A) (MvPolynomial.idealOfVars σ k)) := by
  have := polynomialOrigin_isMaximal (σ := σ) (k := k)
  let eR := IsLocalization.AtPrime.equivQuotMaximalIdeal (MvPolynomial.idealOfVars σ k) R
  let eK := (polynomialOriginResidueEquiv (σ := σ) (k := k)).symm.trans eR
  have : IsAlgClosed (IsLocalRing.ResidueField R) :=
    IsAlgClosed.of_ringEquiv k _ eK
  let eA := Ideal.quotEquivOfEq (closed_chart_maximalIdeal (R := R) (A := A) (σ := σ) (k := k))
  let eA' := Ideal.quotEquivOfEq (Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := A))
  have hlocal := local_unramified_base_bijective (R := R) (A := A)
  have heq : eA.toRingHom.comp (quotientBaseMap (A := A) (MvPolynomial.idealOfVars σ k)).toRingHom =
      (eA'.toRingHom.comp (quotientBaseMap (A := A) (IsLocalRing.maximalIdeal R)).toRingHom).comp
        eR.toRingHom := by
    apply RingHom.ext
    intro v
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
    change Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (algebraMap (MvPolynomial σ k) A p) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (algebraMap R A (algebraMap (MvPolynomial σ k) R p))
    rw [IsScalarTower.algebraMap_apply (MvPolynomial σ k) R A]
  have hb : Function.Bijective (eA.toRingHom.comp
      (quotientBaseMap (A := A) (MvPolynomial.idealOfVars σ k)).toRingHom) := by
    rw [heq]
    exact (eA'.bijective.comp hlocal).comp eR.bijective
  refine ⟨fun _ _ h => hb.injective (congrArg eA h), ?_⟩
  intro a
  obtain ⟨p, hp⟩ := hb.surjective (eA a)
  exact ⟨p, eA.injective hp⟩
end ClosedChart
end CartierSections

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_FormalValuation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Weighted valuations on formal power series

Dickson finiteness gives an exponent of least weight, even when some weights
vanish. Initial homogeneous series prove multiplicativity without requiring
a unique exponent of least weight.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace CartierSections.FormalMonomial
section Ring
variable {σ k : Type*} [CommRing k]

/-- Literal coefficient-weight infimum of a formal power series. -/
def value (w : σ → ℝ≥0) (f : MvPowerSeries σ k) : ENNReal :=
  ⨅ (d : σ →₀ ℕ) (_ : MvPowerSeries.coeff d f ≠ 0), (Finsupp.weight w d : ENNReal)

lemma le_value_iff (w : σ → ℝ≥0) {f : MvPowerSeries σ k} {a : ENNReal} :
    a ≤ value w f ↔ ∀ d, MvPowerSeries.coeff d f ≠ 0 →
      a ≤ (Finsupp.weight w d : ENNReal) := by
  simp only [value, le_iInf_iff]

lemma value_le_weight (w : σ → ℝ≥0) {f : MvPowerSeries σ k} {d : σ →₀ ℕ}
    (hd : MvPowerSeries.coeff d f ≠ 0) : value w f ≤ (Finsupp.weight w d : ENNReal) :=
  (le_value_iff w).mp le_rfl d hd

/-- Dickson finiteness gives finitely many minimal exponent vectors. -/
lemma finite_dominated_generators [Fintype σ] (S : Set (σ →₀ ℕ)) :
    ∃ T : Finset (σ →₀ ℕ), (↑T : Set (σ →₀ ℕ)) ⊆ S ∧
      ∀ d ∈ S, ∃ e ∈ T, e ≤ d := by
  classical
  let M : Set (σ →₀ ℕ) := {e | Minimal (fun a => a ∈ S) e}
  have hM : M.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  refine ⟨hM.toFinset, ?_, ?_⟩
  · intro e he
    exact (hM.mem_toFinset.mp he).1
  · intro d hd
    obtain ⟨e, hed, he⟩ := (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal hd
    exact ⟨e, hM.mem_toFinset.mpr he, hed⟩

lemma weight_mono (w : σ → ℝ≥0) : Monotone (Finsupp.weight w : (σ →₀ ℕ) →+ ℝ≥0) := by
  intro a b hab
  obtain ⟨c, rfl⟩ := exists_add_of_le hab
  rw [map_add]
  exact le_add_of_nonneg_right bot_le

lemma exists_initial [Fintype σ] (w : σ → ℝ≥0) {f : MvPowerSeries σ k} (hf : f ≠ 0) :
    ∃ d, MvPowerSeries.coeff d f ≠ 0 ∧
      ∀ e, MvPowerSeries.coeff e f ≠ 0 → Finsupp.weight w d ≤ Finsupp.weight w e := by
  classical
  obtain ⟨e, he⟩ : ∃ e, MvPowerSeries.coeff e f ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    ext d
    simpa using h d
  obtain ⟨T, hTS, hT⟩ := finite_dominated_generators {d | MvPowerSeries.coeff d f ≠ 0}
  obtain ⟨a, ha, hae⟩ := hT e he
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image T (Finsupp.weight w) ⟨a, ha⟩
  refine ⟨d, hTS hd, ?_⟩
  intro b hb
  obtain ⟨c, hc, hcb⟩ := hT b hb
  exact (hmin c hc).trans (weight_mono w hcb)

lemma value_eq_of_initial (w : σ → ℝ≥0) {f : MvPowerSeries σ k} {d : σ →₀ ℕ}
    (hd : MvPowerSeries.coeff d f ≠ 0)
    (hmin : ∀ e, MvPowerSeries.coeff e f ≠ 0 → Finsupp.weight w d ≤ Finsupp.weight w e) :
    value w f = (Finsupp.weight w d : ENNReal) := by
  apply le_antisymm (value_le_weight w hd)
  exact (le_value_iff w).mpr fun e he => ENNReal.coe_le_coe.mpr (hmin e he)

lemma value_attained [Fintype σ] (w : σ → ℝ≥0) {f : MvPowerSeries σ k} (hf : f ≠ 0) :
    ∃ d, MvPowerSeries.coeff d f ≠ 0 ∧ value w f = (Finsupp.weight w d : ENNReal) := by
  obtain ⟨d, hd, hmin⟩ := exists_initial w hf
  exact ⟨d, hd, value_eq_of_initial w hd hmin⟩

@[simp] lemma value_zero (w : σ → ℝ≥0) : value (k := k) w 0 = ⊤ := by
  simp [value]

@[simp] lemma value_one [IsDomain k] (w : σ → ℝ≥0) : value (k := k) w 1 = 0 := by
  have h : value (k := k) w 1 ≤ (Finsupp.weight w 0 : ENNReal) :=
    value_le_weight w (by simp)
  simpa using le_antisymm h bot_le

lemma value_add (w : σ → ℝ≥0) (f g : MvPowerSeries σ k) :
    min (value w f) (value w g) ≤ value w (f+g) := by
  apply (le_value_iff w).mpr
  intro d hd
  by_cases hf : MvPowerSeries.coeff d f = 0
  · have hg : MvPowerSeries.coeff d g ≠ 0 := by
      intro hg
      exact hd (by simp [hf, hg])
    exact (min_le_right _ _).trans (value_le_weight w hg)
  · exact (min_le_left _ _).trans (value_le_weight w hf)

lemma le_value_mul (w : σ → ℝ≥0) (f g : MvPowerSeries σ k) :
    value w f + value w g ≤ value w (f*g) := by
  classical
  apply (le_value_iff w).mpr
  intro d hd
  rw [MvPowerSeries.coeff_mul] at hd
  obtain ⟨⟨a,b⟩, hab, hcoef⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have ha : MvPowerSeries.coeff a f ≠ 0 := left_ne_zero_of_mul hcoef
  have hb : MvPowerSeries.coeff b g ≠ 0 := right_ne_zero_of_mul hcoef
  have hab' : a+b = d := by simpa using hab
  rw [← hab', map_add, ENNReal.coe_add]
  exact add_le_add (value_le_weight w ha) (value_le_weight w hb)

/-- The initial homogeneous series of a given weight. -/
def component (w : σ → ℝ≥0) (a : ℝ≥0) (f : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun d => if Finsupp.weight w d = a then MvPowerSeries.coeff d f else 0

@[simp] lemma coeff_component (w : σ → ℝ≥0) (a : ℝ≥0)
    (f : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (component w a f) =
      if Finsupp.weight w d = a then MvPowerSeries.coeff d f else 0 := rfl

lemma component_mul_at_lower_bounds (w : σ → ℝ≥0) (f g : MvPowerSeries σ k)
    (a b : ℝ≥0)
    (hf : ∀ d, MvPowerSeries.coeff d f ≠ 0 → a ≤ Finsupp.weight w d)
    (hg : ∀ d, MvPowerSeries.coeff d g ≠ 0 → b ≤ Finsupp.weight w d) :
    component w (a+b) (f*g) = component w a f * component w b g := by
  classical
  ext d
  rw [coeff_component, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  by_cases hd : Finsupp.weight w d = a+b
  · rw [if_pos hd]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [coeff_component, coeff_component]
    by_cases hi : MvPowerSeries.coeff ij.1 f = 0
    · simp [hi]
    by_cases hj : MvPowerSeries.coeff ij.2 g = 0
    · simp [hj]
    have hi' := hf ij.1 hi
    have hj' := hg ij.2 hj
    have hs : Finsupp.weight w ij.1 + Finsupp.weight w ij.2 = a+b := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hij, hd]
    have hia : Finsupp.weight w ij.1 = a := le_antisymm
      (le_of_add_le_add_right ((add_le_add (le_refl (Finsupp.weight w ij.1)) hj').trans_eq hs)) hi'
    have hjb : Finsupp.weight w ij.2 = b := by
      rw [hia] at hs
      exact add_left_cancel hs
    simp [hia, hjb]
  · rw [if_neg hd]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    rw [coeff_component, coeff_component]
    by_cases hi : Finsupp.weight w ij.1 = a
    · have hj : Finsupp.weight w ij.2 ≠ b := by
        intro hj
        apply hd
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij, map_add, hi, hj]
      simp [hj]
    · simp [hi]

lemma component_ne_zero (w : σ → ℝ≥0) (f : MvPowerSeries σ k)
    {d : σ →₀ ℕ} (hd : MvPowerSeries.coeff d f ≠ 0) :
    component w (Finsupp.weight w d) f ≠ 0 := by
  intro h
  have hc := congrArg (MvPowerSeries.coeff d) h
  simp only [coeff_component, map_zero] at hc
  exact hd hc

end Ring

section Domain
variable {σ k : Type*} [Fintype σ] [CommRing k] [IsDomain k]

lemma value_mul (w : σ → ℝ≥0) (f g : MvPowerSeries σ k) :
    value w (f*g) = value w f + value w g := by
  classical
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨a, ha, hmin_a⟩ := exists_initial w hf
  obtain ⟨b, hb, hmin_b⟩ := exists_initial w hg
  have hn : component w (Finsupp.weight w a + Finsupp.weight w b) (f*g) ≠ 0 := by
    rw [component_mul_at_lower_bounds w f g _ _ hmin_a hmin_b]
    exact mul_ne_zero (component_ne_zero w f ha) (component_ne_zero w g hb)
  obtain ⟨d, hd⟩ : ∃ d, MvPowerSeries.coeff d
      (component w (Finsupp.weight w a + Finsupp.weight w b) (f*g)) ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    ext d
    simpa using h d
  rw [coeff_component] at hd
  have heq : Finsupp.weight w d = Finsupp.weight w a + Finsupp.weight w b := by
    by_contra h
    exact hd (if_neg h)
  have hcoef : MvPowerSeries.coeff d (f*g) ≠ 0 := by simpa [heq] using hd
  apply le_antisymm _ (le_value_mul w f g)
  rw [value_eq_of_initial w ha hmin_a, value_eq_of_initial w hb hmin_b,
    ← ENNReal.coe_add, ← heq]
  exact value_le_weight w hcoef

/-- Genuine monomial valuation on the formal regular local ring, including
faces with zero weights. -/
def valuation (w : σ → ℝ≥0) : AddValuation (MvPowerSeries σ k) ENNReal :=
  AddValuation.of (value w) (value_zero w) (value_one w) (value_add w) (value_mul w)

@[simp] lemma valuation_apply (w : σ → ℝ≥0) (f : MvPowerSeries σ k) :
    valuation w f = value w f := rfl

end Domain
end CartierSections.FormalMonomial

end

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_ExpansionValuation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Valuations induced by formal expansions

A formal coordinate expansion pulls back the monomial valuation to the
original ring. Injective expansions give finite values on nonzero elements.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace CartierSections
section ExpansionBridge
variable {σ k R : Type*} [Fintype σ] [Field k] [CommRing R] [Algebra k R]

/-- Pull back a formal monomial valuation along an expansion homomorphism. -/
def expansionValuation (θ : R →ₐ[k] MvPowerSeries σ k) (w : σ → ℝ≥0) :
    AddValuation R ENNReal := (FormalMonomial.valuation w).comap θ.toRingHom

lemma expansionValuation_finite (θ : R →ₐ[k] MvPowerSeries σ k)
    (hθ : Function.Injective θ) (w : σ → ℝ≥0) {f : R} (hf : f ≠ 0) :
    expansionValuation θ w f < ⊤ := by
  have hf' : θ f ≠ 0 := by
    intro h
    apply hf
    apply hθ
    simpa using h
  obtain ⟨d, hd, he⟩ := FormalMonomial.value_attained w hf'
  change FormalMonomial.value w (θ f) < ⊤
  rw [he]
  exact ENNReal.coe_lt_top

end ExpansionBridge
end CartierSections

end

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_ChartRetraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Monomial retractions on closed étale charts

The completed local coordinate isomorphism defines a faithful formal
expansion. Its monomial valuation allows boundary faces with zero weights.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace CartierSections
/-- Equal ideals have canonically isomorphic completions. -/
noncomputable def completionIdealCongr {P A : Type*} [CommRing P] [CommRing A]
    [Algebra P A] (I J : Ideal A) (h : I = J) :
    AdicCompletion I A ≃ₐ[P] AdicCompletion J A := by
  subst J
  exact AlgEquiv.refl

section ClosedRetraction
attribute [local instance] polynomialOrigin_isMaximal
universe u
variable {σ k R A : Type u} [Fintype σ] [Field k] [IsAlgClosed k]
  [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A]
  [Algebra (MvPolynomial σ k) R] [Algebra (MvPolynomial σ k) A]
  [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra R A] [IsScalarTower (MvPolynomial σ k) R A]
  [IsLocalization.AtPrime R (MvPolynomial.idealOfVars σ k)]
  [IsLocalHom (algebraMap R A)] [Algebra.FormallyUnramified R A]
  [Algebra.EssFiniteType R A] [Algebra.FormallyEtale (MvPolynomial σ k) A]

include R

/-- The completed coordinate isomorphism at a closed étale point. -/
noncomputable def closedChartEquiv : MvPowerSeries σ k ≃ₐ[MvPolynomial σ k]
    AdicCompletion (IsLocalRing.maximalIdeal A) A := by
  exact (polynomialChartSeriesEquiv
    (closed_chart_base_bijective (R := R) (A := A) (σ := σ) (k := k))).trans
    (completionIdealCongr _ _
      (closed_chart_maximalIdeal (R := R) (A := A) (σ := σ) (k := k)))

noncomputable def closedChartExpansion : A →ₐ[k] MvPowerSeries σ k :=
  chartSeriesExpansion (closedChartEquiv (σ := σ) (k := k) (A := A) (R := R))

omit [IsNoetherianRing A] in
@[simp] lemma closedChartExpansion_coordinate (i : σ) :
    closedChartExpansion (σ := σ) (k := k) (A := A) (R := R)
      (algebraMap (MvPolynomial σ k) A (MvPolynomial.X i)) = MvPowerSeries.X i :=
  chartSeriesExpansion_coordinate _ i

/-- The monomial valuation pulled back by the formal coordinate expansion. -/
noncomputable def closedChartRetraction (w : σ → ℝ≥0) : AddValuation A ENNReal :=
  expansionValuation (closedChartExpansion (σ := σ) (k := k) (A := A) (R := R)) w

lemma closedChartExpansion_injective :
    Function.Injective (closedChartExpansion (σ := σ) (k := k) (A := A) (R := R)) := by
  let e := closedChartEquiv (σ := σ) (k := k) (A := A) (R := R)
  let : Algebra A (MvPowerSeries σ k) := (completionExpansion e.toRingEquiv).toAlgebra
  let : Module.FaithfullyFlat A (MvPowerSeries σ k) :=
    completionExpansion_faithfullyFlat e.toRingEquiv
  exact FaithfulSMul.algebraMap_injective A (MvPowerSeries σ k)

lemma closedChartRetraction_finite (w : σ → ℝ≥0) {f : A} (hf : f ≠ 0) :
    closedChartRetraction (σ := σ) (k := k) (A := A) (R := R) w f < ⊤ :=
  expansionValuation_finite _ (closedChartExpansion_injective (σ := σ) (k := k) (A := A) (R := R)) w hf

end ClosedRetraction
end CartierSections

end

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_FractionValuation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Extending finite valuations to a fraction field

A finite nonnegative valuation on a domain extends uniquely to its fraction
field with values in the extended real line.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace CartierSections

/-- ENNReal, used for nonnegative local-ring values, embedded in the extended
real additive group used on the fraction field. -/
def nonnegToExtendedReal : ENNReal →+ WithTop ℝ :=
  NNReal.toRealHom.toAddMonoidHom.withTopMap

@[simp] theorem nonnegToExtendedReal_top : nonnegToExtendedReal ⊤ = ⊤ := rfl
@[simp] theorem nonnegToExtendedReal_coe (a : NNReal) :
    nonnegToExtendedReal a = ((a : ℝ) : WithTop ℝ) := rfl

lemma nonnegToExtendedReal_monotone : Monotone nonnegToExtendedReal := by
  intro a b hab
  by_cases hb : b = ⊤
  · subst b; simp
  lift b to NNReal using hb with b
  have ha : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hab
  lift a to NNReal using ha with a
  simpa using hab

@[simp] lemma nonnegToExtendedReal_eq_top {a : ENNReal} :
    nonnegToExtendedReal a = ⊤ ↔ a = ⊤ := by
  by_cases ha : a = ⊤
  · simp [ha]
  · lift a to NNReal using ha with a
    simp

section LocalValuation
variable {A : Type*} [CommRing A]

/-- Regard a nonnegative valuation as an extended-real valuation. -/
noncomputable def realLocalValuation (v : AddValuation A ENNReal) : AddValuation A (WithTop ℝ) :=
  v.map nonnegToExtendedReal nonnegToExtendedReal_top nonnegToExtendedReal_monotone

@[simp] lemma realLocalValuation_apply (v : AddValuation A ENNReal) (a : A) :
    realLocalValuation v a = nonnegToExtendedReal (v a) := rfl

end LocalValuation

section FractionField
variable {A K : Type*} [CommRing A] [IsDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K]

lemma realLocalValuation_denominators (v : AddValuation A ENNReal)
    (hv : ∀ a ≠ 0, v a ≠ ⊤) :
    nonZeroDivisors A ≤ (AddValuation.toValuation (realLocalValuation v)).supp.primeCompl := by
  intro a ha
  change realLocalValuation v a ≠ ⊤
  simpa using hv a (mem_nonZeroDivisors_iff_ne_zero.mp ha)

/-- Extend a valuation that is finite on nonzero elements to the fraction field. -/
noncomputable def fractionValuation (v : AddValuation A ENNReal)
    (hv : ∀ a ≠ 0, v a ≠ ⊤) : AddValuation K (WithTop ℝ) :=
  AddValuation.ofValuation ((AddValuation.toValuation (realLocalValuation v)).extendToLocalization
    (realLocalValuation_denominators v hv) K)

@[simp] lemma fractionValuation_algebraMap (v : AddValuation A ENNReal)
    (hv : ∀ a ≠ 0, v a ≠ ⊤) (a : A) :
    fractionValuation (K := K) v hv (algebraMap A K a) = nonnegToExtendedReal (v a) := by
  exact Valuation.extendToLocalization_apply_map_apply
    (AddValuation.toValuation (realLocalValuation v))
    (realLocalValuation_denominators v hv) K a

end FractionField
end CartierSections

end

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_FieldRetraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Monomial retractions on rational function fields

The closed étale chart retraction extends to the chart's fraction field.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace CartierSections
section ClosedRetractionField
universe u
local instance polynomialOrigin_isMaximal_field {σ k : Type u} [Fintype σ] [Field k] :
    (MvPolynomial.idealOfVars σ k).IsMaximal :=
  polynomialOrigin_isMaximal
variable {σ k R A K : Type u} [Fintype σ] [Field k] [IsAlgClosed k]
  [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [IsNoetherianRing A]
  [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [Algebra (MvPolynomial σ k) R] [Algebra (MvPolynomial σ k) A]
  [Algebra k A] [IsScalarTower k (MvPolynomial σ k) A]
  [Algebra R A] [IsScalarTower (MvPolynomial σ k) R A]
  [IsLocalization.AtPrime R (MvPolynomial.idealOfVars σ k)]
  [IsLocalHom (algebraMap R A)] [Algebra.FormallyUnramified R A]
  [Algebra.EssFiniteType R A] [Algebra.FormallyEtale (MvPolynomial σ k) A]

/-- The retraction is a valuation of the chart's actual rational function field. -/
noncomputable def closedChartFieldRetraction (w : σ → NNReal) : AddValuation K (WithTop ℝ) :=
  fractionValuation (closedChartRetraction (σ := σ) (k := k) (A := A) (R := R) w)
    (fun _ hf => (closedChartRetraction_finite (σ := σ) (k := k) (A := A) (R := R) w hf).ne)

@[simp] lemma closedChartFieldRetraction_regular (w : σ → NNReal) (f : A) :
    closedChartFieldRetraction (σ := σ) (k := k) (R := R) (A := A) (K := K) w (algebraMap A K f) =
      nonnegToExtendedReal (closedChartRetraction (R := R) (k := k) w f) :=
  fractionValuation_algebraMap _ _ _

end ClosedRetractionField
end CartierSections

end

end OAI
end

section
-- module Solutions.OAICartierCC.CartierSections_ConeTopology
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Compact normalized monomial cones

Local algebra for uniform Cartier sections.
-/

noncomputable section
open scoped BigOperators NNReal ENNReal

namespace CartierSections
variable {σ k A : Type*} [Fintype σ] [Field k] [CommRing A] [Algebra k A]

/-- The normalized section of a monomial cone; `a i` is the positive
discrepancy of its primitive ray in the application. -/
def normalizedWeights (a : σ → NNReal) : Set (σ → NNReal) :=
  {w | ∑ i, a i * w i = 1}

end CartierSections

end

end OAI
end

section
-- module Solutions.OAICartierCC.CartierChartCompactnessSupport
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open OAI

namespace OAI

noncomputable section
open scoped BigOperators NNReal ENNReal
namespace CartierSections
section ClosedChartFieldTopology
universe u
local instance polynomialOrigin_isMaximal_topology {σ k : Type u} [Fintype σ] [Field k] :
    (MvPolynomial.idealOfVars σ k).IsMaximal :=
  polynomialOrigin_isMaximal

end ClosedChartFieldTopology
end CartierSections

end

end OAI
end


