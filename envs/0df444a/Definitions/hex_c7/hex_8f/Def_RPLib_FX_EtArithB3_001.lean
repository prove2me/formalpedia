-- Prove2me | Definitions.hex_c7.hex_8f.Def_RPLib_FX_EtArithB3_001
-- name    : RPLib_FX_EtArithB3_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T15:55:45.601262+00:00
-- url     : https://prove2.me/theorems/c78f7847-2776-5e00-a61f-89e9cfcf5440
-- title:
--   Arithmetic monodromy along closed immersions: i_* on pi_1, Frobenius, pull-back of F_V, library file 001
-- statement:
--   File 001 of the library for arithmetic monodromy along closed immersions (the map i_* on pi_1, Frobenius elements, pull-back of F_V): declarations re-hosted from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
--   * `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
--   * `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
--   * `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
--   * `S4.Def_RP_EtArith_B3_PullA`: S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`
--
--   **Formalization note.** One file of a library formalizing arithmetic monodromy along a closed immersion $i\colon \operatorname{Spec} B \to \operatorname{Spec} A$ of normal noetherian domains ($B = A/P$ with $A_P$ a discrete valuation ring): a ring map $w\colon O_A \to O_B$ between the integral closures of $A$ and $B$ in their maximal unramified extensions extending $A \to B$ (`IsPullPt w`, existence `exists_pullPt`, via separability and unramifiedness of residue extensions), the induced homomorphism `iStar w hw : Pi1 B L →* Pi1 A K` onto the decomposition group of `ker w` (`iStar_spec`, `continuous_iStar`), the transport of Frobenius elements (`isFrobAt_iStar`, `isFrobPt_iStar`) and the pull-back of the lisse sheaf $F_V(\rho)$ along $i$ (`pull_FV_iso`: $i^* F_V(\rho) \cong F_V(\rho_2)$ with monodromy $\rho \circ i_*$). It builds on the Galois cover, étale fundamental group and étale sheaf libraries (`RPLib_FX_EtP1_*`, `RPLib_FX_EtPBC_*`, `RPLib_FX_EtArithB1_*`, ...). The declarations of each library module are re-hosted verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module, in dependency order; declarations no later result uses are left out. They are definitions together with proved lemmas (no `sorry`), so that later files and solution files can import them.
-- source:
--   SGA 1, Exposé V (decomposition and inertia groups, functoriality of the fundamental group); P. Deligne, La conjecture de Weil II, Publ. Math. IHÉS 52 (1980), §1.1; SGA 4, Exposé VIII (pull-back of étale sheaves); J. Neukirch, Algebraic Number Theory, Chapter I, §9 (Hilbert ramification theory)

import Mathlib
import Definitions.hex_2b.hex_5e.Def_RPLib_FX_EtArithB1_007

/-!
# Arithmetic monodromy along closed immersions (i_* on pi_1, Frobenius, pull-back of F_V), library file 001

Declarations of the formalization of arithmetic monodromy along a closed immersion Spec B → Spec A of
normal noetherian domains (B = A/P, A_P a discrete valuation ring): a point w : O_A → O_B of the
pro-charts over A → B (IsPullPt, exists_pullPt), the induced continuous map iStar w hw : Pi1 B L →* Pi1 A K
onto the decomposition group of ker w (iStar_spec, continuous_iStar), the transport of Frobenius elements
(isFrobAt_iStar, isFrobPt_iStar) and the pull-back of the lisse sheaf F_V along i (pull_FV_iso), re-hosted
declaration by declaration from the library modules below, on top of the Galois cover, étale fundamental
group and étale sheaf libraries RPLib_FX_EtP1_*, RPLib_FX_EtPBC* and RPLib_FX_EtArithB1_*. Each module
contributes the declarations assigned to this file, copied verbatim with the module's own `namespace` /
`open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CurveCoh_Curve`: S4-CurveCoh, part 7: the curve instance
* `S4.Def_RP_EtArith_B3_Act`: S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart
* `S4.Def_RP_EtArith_B3_EmbW`: S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`
* `S4.Def_RP_EtArith_B3_Frob`: S4-EtArith-B3 (b) FROB and the geometric part
* `S4.Def_RP_EtArith_B3_PullA`: S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CurveCoh_Curve =====
section

/-!
# S4-CurveCoh, part 7: the curve instance

`U = Spec A` with function field `K` (for the project's curves `K = 𝔽_q(X)`), `π₁(U) = Gal(K_U/K)`
(`Pi1 A K`, S4-GalCover, Krull topology, compact).

* Constants: `IsConst q x` (`x ∈ 𝔽_{qⁿ}` for some `n ≥ 1`); the geometric fundamental group
  `pi1geo A K q = π₁(U ⊗ 𝔽̄_q)`, the automorphisms fixing every constant: closed (`pi1geo_isClosed`), normal,
  compact (`pi1geo_compactSpace`, used by the colimit description `curveH1_exists_finite_level`).
* Frobenius lifts `IsFrobLift A K q φ` (`φ x = x^q` on constants): two lifts differ by `π₁^geo`
  (`IsFrobLift.inv_mul_mem`). The EXISTENCE of a lift (the constant-field extensions are unramified, so lie in `K_U`)
  is not proved here: every statement takes the lift `φ` as an argument (supplied by S4-Kummer / CP4a).
* Boundary: for a chart ring `R0` with fraction field `K` (for `∞`: `R0 = O_∞`, S3-Places `Places.Oinf`), the
  pro-chart `proChart A K R0 = integralClosure R0 K_U` with its `π₁(U)`-action; `BdryData` chooses representatives
  `P s` of the `π₁^geo`-orbits of the boundary points (a `π₁(U)`-stable predicate `B`, for `∞` the nonzero primes);
  `I s = BdryData.inertia s` is the inertia group (review R5). `conj_mem_inertia_smul`: inertia is transported by
  conjugation, so every `ψ` permutes the boundary (`BdryData.exists_compat`, giving the data of `frobH1c`).
  Two boundary families (e.g. `∞` and finite removed points) combine with `bdryCompat_sum`.
* Curve cohomology (any commutative coefficient ring `Λ`, review R19): `curveH0/H1/H1c/H1par/H2c` and the
  GEOMETRIC Frobenius `geomFrobH0/H1/H1c/Bdry/H2c` (`F = T_{φ⁻¹}`, `q` on `H²_c`), the exact sequence `curve_les`,
  Frobenius compatibility `geomFrob_les`.
* Lisse coefficients `IsLisse ρ` (open kernel): they factor through a finite Galois etale cover
  (`IsLisse.exists_cover`, via S4-GalCover `exists_cover_of_isOpen`).
* Sanity: `curveH0_trivialEquiv` (`H⁰(Λ) = Λ`, e.g. `Λ = ℤ/lⁿ`), `curveH2c_trivialEquiv` with
  `geomFrobH2c_trivial` (`F = q` on `H²_c(Λ) = Λ(-1)`), `finrank_curveH1c_trivial` (rank of `H¹_c(Λ)` is
  `#boundary - 1` when `H¹_par = 0`, e.g. on `U_j` where S4-Kummer gives `Pic(Ū_j) = 0`).
-/

set_option autoImplicit false

open scoped Pointwise

namespace RamanujanPetersson
namespace CurveCoh

noncomputable section

/-! ## Constants and the geometric fundamental group -/

section Geo

variable (A K : Type) [CommRing A] [Field K] [Algebra A K] (q : ℕ)

/-! ## Boundary points and their inertia -/

section Boundary

end Boundary

/-! ## Curve cohomology and the geometric Frobenius -/

section Cohomology

variable {A K} {R0 : Type} [CommRing R0] [Algebra R0 K] [Algebra R0 (maxUnram A K)]
  [IsScalarTower R0 K (maxUnram A K)] {S : Type}
  {Λ : Type} [CommRing Λ] {M : Type} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ (Pi1 A K) M)

/-! ## Lisse coefficients -/

/-- A lisse sheaf on `U` in the `π₁` model: a representation of `π₁(U)` with open kernel. -/
def IsLisse : Prop := IsOpen (ρ.ker : Set (Pi1 A K))

end Cohomology

/-! ## Sanity checks for the constant sheaf -/

section Sanity

end Sanity

end Geo

/-! ## The boundary at infinity (S3-Places) -/

section Infinity

end Infinity

end

end CurveCoh
end RamanujanPetersson


end

-- ===== S4.Def_RP_EtArith_B3_Act =====
section

/-!
# S4-EtArith-B3 (a), step Act: `π₁` of a closed curve acts through a point of the pro-chart

`A` a normal domain (the chart of `A^2`), `K = Frac A`, `B` an `A`-algebra (the curve `C = Spec B ⊂ Spec A`),
`L = Frac B`, `O_A = proChart A K A`, `O_B = proChart B L B`, and `w : O_A → O_B` a ring map restricting to
`A → B` (`IsPullPt w`).
* `splits_minpoly`: `minpoly A b` splits in `O_A`; hence **`smul_mem_range`**: `σ • w b ∈ range w` for `σ ∈ π₁(B)`;
* `resAut w hw σ`: the induced automorphism of `O_A ⧸ ker w` over `A ⧸ (ker w).under A`;
* `exists_stab`: `Stab(Q) ↠ Aut((O_A ⧸ Q)/(A ⧸ Q ∩ A))` (profinite Mathlib theorem; local copy of CP4a's lemma);
* `exists_lift`, `lift_unique`: some unique `δ ∈ π₁(A)` has `w (δ • b) = σ • w b` (trivial inertia);
* **`iStar w hw : π₁(B) →* π₁(A)`** with `iStar_spec` and `iStar_smul_ker` (it lands in the decomposition group).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section Act

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B]

/-- `w : O_A → O_B` restricts to `A → B` on constants of the charts. -/
def IsPullPt (w : proChart A K A →+* proChart B L B) : Prop :=
  ∀ a : A, w (algebraMap A _ a) = algebraMap B _ (algebraMap A B a)

/-- `π₁(B)` fixes `B` inside `O_B`. -/
theorem smul_algebraMap_B (σ : Pi1 B L) (c : B) :
    σ • algebraMap B (proChart B L B) c = algebraMap B (proChart B L B) c := by
  apply Subtype.ext
  show σ (algebraMap B (maxUnram B L) c) = algebraMap B (maxUnram B L) c
  rw [IsScalarTower.algebraMap_apply B L (maxUnram B L), AlgEquiv.commutes]

variable [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]

/-- The monic `minpoly A b` of `b ∈ O_A` splits in `O_A`. -/
theorem splits_minpoly (b : proChart A K A) :
    ((minpoly A (b : maxUnram A K)).map (algebraMap A (proChart A K A))).Splits := by
  have hb : IsIntegral A (b : maxUnram A K) := b.2
  have hK : minpoly K (b : maxUnram A K) = (minpoly A (b : maxUnram A K)).map (algebraMap A K) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' K hb
  have hsp : ((minpoly A (b : maxUnram A K)).map (algebraMap A (maxUnram A K))).Splits := by
    have h := Normal.splits (inferInstance : Normal K (maxUnram A K)) (b : maxUnram A K)
    rwa [hK, Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at h
  refine Splits.of_splits_map_of_injective (i := algebraMap (proChart A K A) (maxUnram A K))
    Subtype.val_injective ?_ fun r hr => ?_
  · rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  · rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at hr
    have hr0 : aeval r (minpoly A (b : maxUnram A K)) = 0 := by
      rw [mem_roots', IsRoot.def, eval_map_algebraMap] at hr
      exact hr.2
    have hri : IsIntegral A r := ⟨_, minpoly.monic hb, by rwa [← aeval_def]⟩
    exact ⟨⟨r, hri⟩, rfl⟩

/-- `aeval b (minpoly A b) = 0` inside `O_A`. -/
theorem aeval_minpoly_O (b : proChart A K A) : aeval b (minpoly A (b : maxUnram A K)) = 0 := by
  apply Subtype.val_injective
  rw [Polynomial.aeval_subalgebra_coe]
  exact minpoly.aeval A _

/-- Evaluation through `w` of an `A`-polynomial. -/
theorem eval_map_w (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w) (f : A[X]) (b : proChart A K A) :
    (f.map (algebraMap A B)).eval₂ (algebraMap B (proChart B L B)) (w b) = w (aeval b f) := by
  rw [eval₂_map, aeval_def, hom_eval₂]
  congr 1
  exact (RingHom.ext fun a => hw a).symm

theorem quotientKerEquivRange_mk (w : proChart A K A →+* proChart B L B) (b : proChart A K A) :
    ((RingHom.quotientKerEquivRange w (Ideal.Quotient.mk _ b) : w.range) : proChart B L B) = w b := rfl

end Act

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_EmbW =====
section

/-!
# S4-EtArith-B3 (E), step EmbW: existence of a pro-chart point `w`

`A → B` onto with kernel `P`, `A` a noetherian normal domain, `A_P` a DVR (consumers: `P = (f)` in
`k'[T₁, T₂]`).
* `exists_psi`: a ring map `ψ : O_A → L̄` compatible with `A → B → L` (a prime `Q₁` of `O_A` over `P`,
  then `IsAlgClosed.lift` of the integral `B`-domain `O_A ⧸ Q₁`);
* `psi_mem_maxUnram`: `ψ(O_A) ⊆ L_U = maxUnram B L` (each `x` lies in a finite level `L0`, and
  `L(ψ(O_{L0})) ∈ unramSet B L` by EmbU);
* `wOf`, **`exists_pullPt`**: a ring map `w : O_A → O_B` with `IsPullPt w` (the input of Act/Cont/Frob).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1

section EmbW

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Field L] [Algebra B L] [IsFractionRing B L]
  [Algebra A B]

theorem algebraMap_O_injective : Function.Injective (algebraMap A (proChart A K A)) := by
  intro x y h
  have h1 := congrArg (fun z : proChart A K A => ((z : maxUnram A K) : AlgebraicClosure K)) h
  change algebraMap A (AlgebraicClosure K) x = algebraMap A (AlgebraicClosure K) y at h1
  rw [IsScalarTower.algebraMap_apply A K (AlgebraicClosure K) x,
    IsScalarTower.algebraMap_apply A K (AlgebraicClosure K) y] at h1
  exact IsFractionRing.injective A K ((algebraMap K _).injective h1)

/-- `B ≅ A ⧸ P → O_A ⧸ Q₁`. -/
def betaQ (hs : Function.Surjective (algebraMap A B)) (Q1 : Ideal (proChart A K A))
    (hQ1 : RingHom.ker (algebraMap A B) ≤ Q1.comap (algebraMap A (proChart A K A))) :
    B →+* proChart A K A ⧸ Q1 :=
  (Ideal.quotientMap Q1 (algebraMap A (proChart A K A)) hQ1).comp
    (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom

theorem betaQ_algebraMap (hs : Function.Surjective (algebraMap A B)) (Q1 : Ideal (proChart A K A))
    (hQ1 : RingHom.ker (algebraMap A B) ≤ Q1.comap (algebraMap A (proChart A K A))) (a : A) :
    betaQ hs Q1 hQ1 (algebraMap A B a) = Ideal.Quotient.mk Q1 (algebraMap A _ a) := by
  have e : (RingHom.quotientKerEquivOfSurjective hs).symm (algebraMap A B a) =
      Ideal.Quotient.mk _ a := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  show Ideal.quotientMap Q1 (algebraMap A (proChart A K A)) hQ1
    ((RingHom.quotientKerEquivOfSurjective hs).symm (algebraMap A B a)) = _
  rw [e, Ideal.quotientMap_mk]

theorem betaQ_injective (hs : Function.Surjective (algebraMap A B)) (Q1 : Ideal (proChart A K A))
    (hQ1 : Q1.comap (algebraMap A (proChart A K A)) = RingHom.ker (algebraMap A B)) :
    Function.Injective (betaQ hs Q1 hQ1.ge) := by
  have h1 : Function.Injective (Ideal.quotientMap Q1 (algebraMap A (proChart A K A)) hQ1.ge) :=
    Ideal.quotientMap_injective' hQ1.le
  exact h1.comp (RingHom.quotientKerEquivOfSurjective hs).symm.injective

/-- **A point `ψ : O_A → L̄` over `A → B → L`.** -/
theorem exists_psi (hs : Function.Surjective (algebraMap A B)) :
    ∃ ψ : proChart A K A →+* AlgebraicClosure L, ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)) := by
  have hbot : (⊥ : Ideal (proChart A K A)).comap (algebraMap A (proChart A K A)) ≤
      RingHom.ker (algebraMap A B) := fun a ha => by
    have h0 : algebraMap A (proChart A K A) a = algebraMap A (proChart A K A) 0 := by
      rw [map_zero]
      exact Ideal.mem_bot.mp (Ideal.mem_comap.mp ha)
    rw [algebraMap_O_injective h0]
    exact zero_mem _
  haveI : (RingHom.ker (algebraMap A B)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q1, -, hQ1p, hQ1⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker (algebraMap A B)) ⊥ hbot
  letI : Algebra B (proChart A K A ⧸ Q1) := (betaQ hs Q1 hQ1.ge).toAlgebra
  have hc : (algebraMap B (proChart A K A ⧸ Q1)).comp (algebraMap A B) =
      (Ideal.Quotient.mk Q1).comp (algebraMap A (proChart A K A)) :=
    RingHom.ext fun a => betaQ_algebraMap hs Q1 hQ1.ge a
  haveI : Module.IsTorsionFree B (proChart A K A ⧸ Q1) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (betaQ_injective hs Q1 hQ1)
  haveI : Module.IsTorsionFree B (AlgebraicClosure L) := by
    refine Module.isTorsionFree_iff_algebraMap_injective.2 ?_
    rw [IsScalarTower.algebraMap_eq B L (AlgebraicClosure L)]
    exact (algebraMap L _).injective.comp (IsFractionRing.injective B L)
  haveI : Algebra.IsIntegral B (proChart A K A ⧸ Q1) := ⟨fun z => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hx : IsIntegral A (x : maxUnram A K) := x.2
    refine ⟨(minpoly A (x : maxUnram A K)).map (algebraMap A B), (minpoly.monic hx).map _, ?_⟩
    rw [eval₂_map, hc, ← hom_eval₂, ← aeval_def, aeval_minpoly_O, map_zero]⟩
  haveI : Algebra.IsAlgebraic B (proChart A K A ⧸ Q1) := Algebra.IsIntegral.isAlgebraic
  let ψD : (proChart A K A ⧸ Q1) →ₐ[B] AlgebraicClosure L := IsAlgClosed.lift
  refine ⟨ψD.toRingHom.comp (Ideal.Quotient.mk Q1), fun a => ?_⟩
  show ψD (Ideal.Quotient.mk Q1 (algebraMap A _ a)) = _
  rw [← betaQ_algebraMap hs Q1 hQ1.ge a]
  exact (ψD.commutes (algebraMap A B a)).trans
    (IsScalarTower.algebraMap_apply B L (AlgebraicClosure L) _)

/-- The inclusion `integralClosure A L0 → O_A` for `L0 ≤ K_U`. -/
def jO (L0 : IntermediateField K (AlgebraicClosure K)) (hle : L0 ≤ maxUnram A K) :
    integralClosure A L0 →+* proChart A K A where
  toFun y := ⟨IntermediateField.inclusion hle (y : L0), IsIntegral.map (IntermediateField.inclusion hle) y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (IntermediateField.inclusion hle) (x : L0) y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (IntermediateField.inclusion hle) (x : L0) y)

variable (P : Ideal A) [P.IsPrime] (hP : ∀ a, a ∈ P ↔ algebraMap A B a = 0)
  (Rp : Subalgebra A K) [IsLocalization P.primeCompl Rp] [IsLocalRing Rp] [IsDedekindDomain Rp]

/-- The inclusion `K_U(B) → L̄` over `B`. -/
def valMU : maxUnram B L →ₐ[B] AlgebraicClosure L :=
  { (maxUnram B L).val.toRingHom with commutes' := fun _ => rfl }

omit [IsDomain B] [IsFractionRing B L] in
theorem isIntegral_psi_O (ψ : proChart A K A →+* AlgebraicClosure L)
    (hψ : ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))
    (x : proChart A K A) : IsIntegral B (ψ x) := by
  have hx : IsIntegral A (x : maxUnram A K) := x.2
  refine ⟨(minpoly A (x : maxUnram A K)).map (algebraMap A B), (minpoly.monic hx).map _, ?_⟩
  have hc : ψ.comp (algebraMap A (proChart A K A)) =
      (algebraMap L (AlgebraicClosure L)).comp ((algebraMap B L).comp (algebraMap A B)) :=
    RingHom.ext hψ
  rw [eval₂_map, IsScalarTower.algebraMap_eq B L (AlgebraicClosure L), RingHom.comp_assoc, ← hc,
    ← hom_eval₂, ← aeval_def, aeval_minpoly_O, map_zero]

/-- The point `w : O_A → O_B` from `ψ`. -/
def wOf (ψ : proChart A K A →+* AlgebraicClosure L)
    (hψ : ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))
    (hU : ∀ x, ψ x ∈ maxUnram B L) : proChart A K A →+* proChart B L B where
  toFun x := ⟨⟨ψ x, hU x⟩,
    (isIntegral_algHom_iff (valMU (B := B) (L := L)) fun _ _ h => Subtype.val_injective h).1
      (isIntegral_psi_O ψ hψ x)⟩
  map_one' := Subtype.ext (Subtype.ext (map_one ψ))
  map_mul' x y := Subtype.ext (Subtype.ext (map_mul ψ x y))
  map_zero' := Subtype.ext (Subtype.ext (map_zero ψ))
  map_add' x y := Subtype.ext (Subtype.ext (map_add ψ x y))

theorem isPullPt_wOf (ψ : proChart A K A →+* AlgebraicClosure L)
    (hψ : ∀ a, ψ (algebraMap A _ a) =
      algebraMap L (AlgebraicClosure L) (algebraMap B L (algebraMap A B a)))
    (hU : ∀ x, ψ x ∈ maxUnram B L) : IsPullPt (wOf ψ hψ hU) := fun a =>
  Subtype.ext (Subtype.ext ((hψ a).trans (IsScalarTower.algebraMap_apply B L (AlgebraicClosure L) _).symm))

end EmbW

section Exists

end Exists

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_Frob =====
section

/-!
# S4-EtArith-B3 (b) FROB and the geometric part

`B` a quotient of `A` (`algebraMap A B` onto), `w : O_A → O_B` with `IsPullPt w`, `i_* = iStar w hw`.
* **`isFrobAt_iStar`**: a Frobenius `F` at `M' ⊂ O_B` over `m ⊂ B` goes to the Frobenius at `w⁻¹ M'` over
  `m ∩ A` (`#(A/(m ∩ A)) = #(B/m)`, `card_quot_comap`);
* **`isConj_iStar_of_isFrobAt`**: every Frobenius of `π₁(A)` at a prime over `m ∩ A` is conjugate to `i_* F`;
* `isFrobPt_iStar`: the same for `Lefschetz.IsFrobPt` (points `u : B → Ω` pull back to `u ∘ (A → B)`);
* **`iStar_mem_pi1geo`**: `i_*(π₁geo(C)) ⊆ π₁geo(A)` (`q = p^e`, `e > 0`, `char K = p`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Polynomial
open scoped Pointwise

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson GalCover CurveCoh EtPi1 Lefschetz

section Frob

variable {A K B L : Type} [CommRing A] [Field K] [Algebra A K] [CommRing B] [Field L] [Algebra B L]
  [Algebra A B] [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)

omit [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] in
include hw in
/-- Frobenius elements at points (`Lefschetz.IsFrobPt`) pull back along `i_*`. -/
theorem isFrobPt_iStar' {Ω : Type} [Field Ω] (Fr : Ω →+* Ω) (u : B →+* Ω) {F : Pi1 B L} {δ : Pi1 A K}
    (hδ : ∀ b, w (δ • b) = F • w b) (hF : IsFrobPt B L Fr u F) :
    IsFrobPt A K Fr (u.comp (algebraMap A B)) δ := by
  obtain ⟨v, hv, hvF⟩ := hF
  refine ⟨v.comp w, RingHom.ext fun a => ?_, fun b => ?_⟩
  · show v (w (algebraMap A _ a)) = u (algebraMap A B a)
    rw [hw a, ← hv]
    rfl
  · show v (w (δ • b)) = Fr (v (w b))
    rw [hδ]
    exact hvF (w b)

end Frob

end RamanujanPetersson.EtArithB3

end

end

-- ===== S4.Def_RP_EtArith_B3_PullA =====
section

/-!
# S4-EtArith-B3 (c), step PullA: the fibre representation of `i^* F_V` is `ρ ∘ resL ∘ i_*`

`i = iSp : Spec B → Spec A` for `A → B` (in use: the closed immersion of a curve), `w` a pro-chart point
(`IsPullPt w`), `i_* = iStar w hw`, `F_V = FV (coverOf A K L1 hL1) Λ ρ`.
* `jL`, `gamB`: `O_{L1} → O_A → O_B → K_U(B) → κ(η_B)^sep`; `lB = Spec gamB` lifts the geometric point
  `sB = η̄_B ≫ i` of `Spec A` to the cover (`hlB`);
* `actOfL_galSpec`: `σ ∈ Gal(η_B)` acts on the lift through `resL (i_* (genToPi1 σ))` (cf. GalGen's `galFV_gen`);
* `pullConj`, `fibRep_conj`: generic conjugation lemmas for `pullStalkIso` (all heavy data abstracted, so kernel
  checks stay cheap); `ePullE_conj`, `ePullE_fib`: the same for `F_V` with the stalk isomorphism `E` abstracted;
* the stalk isomorphism is `pullStalkIso ≪≫ stalkFVAt sB lB hlB : (i^* F_V)_{η̄_B} ≅ (F_V)_{sB} ≅ V`;
* **`ePull_fibRep`**: it sends `fibRep (i^* F_V) g` to `piRep ρ (i_* g)` for all `g ∈ π₁(B)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Limits Opposite

noncomputable section

namespace RamanujanPetersson.EtArithB3

open RamanujanPetersson.EtSheaves RamanujanPetersson.EtSheaves.GenBr RamanujanPetersson.EtSheaves.TorSec
  RamanujanPetersson.EtSheaves.EssSurj RamanujanPetersson.EtLpsi RamanujanPetersson.EtArithB1 GalCover
  RamanujanPetersson.CurveCoh RamanujanPetersson.EtPi1

attribute [local instance] GalCover.ring GalCover.dom GalCover.alg GalCover.inj GalCover.fin GalCover.grp GalCover.fG GalCover.act GalCover.gal

section Gen

variable {Λ : Type} [CommRing Λ] {X Y : Scheme.{0}} (f : X ⟶ Y) (s : GeomPt X) (F : EtSh Λ Y)
  {M : ModuleCat.{0} Λ} (e : ((s.map f).stalkF Λ).obj F ≅ M)

theorem pullConj_hom (v : (s.stalkF Λ).obj ((pull f Λ).obj F)) :
    ((pullStalkIso f Λ s).app F ≪≫ e).hom.hom v = e.hom.hom (((pullStalkIso f Λ s).hom.app F).hom v) := rfl

/-- Conjugating `τ` by `(f^*F)_s ≅ F_(s ≫ f) ≅ M`. -/
theorem pullConj {τ : Spec (CommRingCat.of s.Ω) ⟶ Spec (CommRingCat.of s.Ω)} (hτ : τ ≫ s.pt = s.pt)
    (g : M → M) (h : ∀ u, (((s.map f).stalkAut Λ τ (map_aut f s hτ)).app F).hom (e.inv.hom u) = e.inv.hom (g u))
    (v : (s.stalkF Λ).obj ((pull f Λ).obj F)) :
    ((pullStalkIso f Λ s).app F ≪≫ e).hom.hom (((s.stalkAut Λ τ hτ).app ((pull f Λ).obj F)).hom v) =
      g (((pullStalkIso f Λ s).app F ≪≫ e).hom.hom v) := by
  rw [pullConj_hom, pullConj_hom, stalkAut_pullStalkIso_apply]
  exact iso_conj Λ e _ _ h _

end Gen

section PullA

variable {A K B L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [IsIntegrallyClosed A] [IsNoetherianRing A] [CommRing B] [IsDomain B] [Field L] [Algebra B L]
  [IsFractionRing B L] [IsIntegrallyClosed B] [Algebra A B]
  (w : proChart A K A →+* proChart B L B) (hw : IsPullPt w)
  (L1 : IntermediateField K (AlgebraicClosure K)) (hL1 : L1 ∈ unramSet A K)

/-- The morphism `i : Spec B → Spec A`. -/
abbrev iSp : SX B ⟶ SX A := Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- The inclusion `O_{L1} → O_A`. -/
def jL : integralClosure A L1 →+* proChart A K A where
  toFun y := ⟨IntermediateField.inclusion (le_maxUnram A K L1 hL1) (y : L1),
    IsIntegral.map (IntermediateField.inclusion (le_maxUnram A K L1 hL1)) y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul (IntermediateField.inclusion (le_maxUnram A K L1 hL1)) (x : L1) y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (IntermediateField.inclusion (le_maxUnram A K L1 hL1)) (x : L1) y)

theorem jL_algebraMap (a : A) :
    jL L1 hL1 (algebraMap A (integralClosure A L1) a) = algebraMap A (proChart A K A) a :=
  Subtype.ext ((gam_algebraMap A K L1 hL1 a).trans
    (IsScalarTower.algebraMap_apply A K (maxUnram A K) a).symm)

/-- `O_{L1} → O_A → O_B → K_U(B) → κ(η_B)^sep`. -/
def gamB : (coverOf A K L1 hL1).B →+* SeparableClosure (genField B) :=
  (genEmb B L).comp ((integralClosure B (maxUnram B L)).val.toRingHom.comp (w.comp (jL L1 hL1)))

include hw in
theorem gamB_algebraMap (a : A) :
    gamB w L1 hL1 (algebraMap A (integralClosure A L1) a) = iotaG B (algebraMap A B a) := by
  show genEmb B L ((w (jL L1 hL1 (algebraMap A (integralClosure A L1) a)) : maxUnram B L)) = _
  rw [jL_algebraMap, hw a, iotaG_eq B L]
  exact congrArg (genEmb B L) (IsScalarTower.algebraMap_apply B L (maxUnram B L) _)

/-- The geometric point `η̄_B ≫ i` of `Spec A`. -/
abbrev sB : GeomPt (SX A) := (geomPtAt (genPt B)).map (iSp (A := A) (B := B))

/-- The lift of `sB` to the cover `Spec O_{L1}` given by `gamB`. -/
def lB : Spec (CommRingCat.of (sB (A := A) (B := B)).Ω) ⟶ SY (coverOf A K L1 hL1) :=
  Spec.map (CommRingCat.ofHom (gamB w L1 hL1))

include hw in
theorem hlB : lB w L1 hL1 ≫ pr (coverOf A K L1 hL1) = (sB (A := A) (B := B)).pt := by
  change Spec.map (CommRingCat.ofHom (gamB w L1 hL1)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (coverOf A K L1 hL1).B)) =
    (geomPtAt (genPt B)).pt ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))
  rw [← specMap_iotaG B]
  refine (Spec.map_comp _ _).symm.trans (Eq.trans ?_ (Spec.map_comp _ _))
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
  exact gamB_algebraMap w hw L1 hL1 a

theorem galSpec_sB (σ : Gal (genPt B)) :
    galSpec (genPt B) σ ≫ (sB (A := A) (B := B)).pt = (sB (A := A) (B := B)).pt :=
  map_aut (iSp (A := A) (B := B)) (geomPtAt (genPt B)) (galSpec_comp (genPt B) σ)

/-- A stalk isomorphism `I` of `i^* G` that is `Gal(η_B)`-equivariant through `genToPi1` is `π₁(B)`-equivariant
for the fibre representation. -/
theorem fibRep_conj (Λ : Type) [CommRing Λ] (G : EtSh Λ (SX A)) (hG : IsLisse Λ ((pull (iSp (A := A) (B := B)) Λ).obj G))
    {N : ModuleCat.{0} Λ} (I : (pull (iSp (A := A) (B := B)) Λ ⋙ (geomPtAt (genPt B)).stalkF Λ).obj G ≅ N)
    (r : Pi1 B L → N → N)
    (h : ∀ (σ : Gal (genPt B)) (y : stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj G) (genPt B)),
      I.hom.hom (galRep Λ ((pull (iSp (A := A) (B := B)) Λ).obj G) (genPt B) σ y) = r (genToPi1 B L σ) (I.hom.hom y))
    (g : Pi1 B L) (y : stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj G) (genPt B)) :
    I.hom.hom (fibRep B L ((pull (iSp (A := A) (B := B)) Λ).obj G) hG g y) = r g (I.hom.hom y) := by
  obtain ⟨σ, rfl⟩ := genToPi1_surjective B L g
  rw [fibRep_genToPi1]
  exact h σ y

variable (Λ : Type) [CommRing Λ] {V : Type} [AddCommGroup V] [Module Λ V]
  (ρ : Representation Λ (coverOf A K L1 hL1).G V)

/-- `pullConj` for `F_V`, with the stalk isomorphism `E` at `sB` abstracted (keeps kernel checks cheap). -/
theorem ePullE_conj (σ : Gal (genPt B)) (E : ((sB (A := A) (B := B)).stalkF Λ).obj (FV (coverOf A K L1 hL1) Λ ρ) ≅ ModuleCat.of Λ V)
    (g : V → V)
    (hE : ∀ u, ((((geomPtAt (genPt B)).map (iSp (A := A) (B := B))).stalkAut Λ (galSpec (genPt B) σ)
      (map_aut (iSp (A := A) (B := B)) (geomPtAt (genPt B)) (galSpec_comp (genPt B) σ))).app (FV (coverOf A K L1 hL1) Λ ρ)).hom (E.inv.hom u) =
        E.inv.hom (g u))
    (v : stalk Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) (genPt B)) :
    ((pullStalkIso (iSp (A := A) (B := B)) Λ (geomPtAt (genPt B))).app (FV (coverOf A K L1 hL1) Λ ρ) ≪≫ E).hom.hom (galRep Λ ((pull (iSp (A := A) (B := B)) Λ).obj (FV (coverOf A K L1 hL1) Λ ρ)) (genPt B) σ v) =
      g (((pullStalkIso (iSp (A := A) (B := B)) Λ (geomPtAt (genPt B))).app (FV (coverOf A K L1 hL1) Λ ρ) ≪≫ E).hom.hom v) := by
  rw [galRep_apply]
  exact pullConj iSp (geomPtAt (genPt B)) (FV (coverOf A K L1 hL1) Λ ρ) E (galSpec_comp (genPt B) σ) g hE v

end PullA

end RamanujanPetersson.EtArithB3

end

end


