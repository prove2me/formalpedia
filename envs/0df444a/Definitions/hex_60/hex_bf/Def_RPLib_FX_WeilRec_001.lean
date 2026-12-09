-- Prove2me | Definitions.hex_60.hex_bf.Def_RPLib_FX_WeilRec_001
-- name    : RPLib_FX_WeilRec_001
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:02:27.724204+00:00
-- url     : https://prove2.me/theorems/60bf44ff-f4e8-5a73-b0b3-fe926b93fa24
-- title:
--   Weil reciprocity on a function field over an algebraically closed field, library file 001
-- statement:
--   File 001 of the library for Weil reciprocity on a function field over an algebraically closed field: declarations from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CupDuality_WeilEv`: Weil reciprocity part W0: values of functions at places
--   * `S4.Def_RP_CupDuality_WeilFib1`: Weil reciprocity part W1: the norm commutes with `x ↦ c`
--   * `S4.Def_RP_CupDuality_WeilFib2`: Weil reciprocity part W2: the norm on a fibre is a product of values
--   * `S4.Def_RP_CupDuality_WeilPush`: Weil reciprocity part W3: the norm as a pushforward of divisors
--   * `S4.Def_RP_CupDuality_WeilRep`: Weil reciprocity part W4: polynomial denominators
--
--   **Formalization note.** One file of a library formalizing Weil reciprocity on a function field: for $K$ an algebraically closed field and $F$ a finite separable extension of $K(x)$ (`FunctionField K F`, `Algebra.IsSeparable (RatFunc K) F`), with places `Places.Place K F` = the height-one primes of the integral closure of $K[x]$ in $F$ (finite places) together with those of the integral closure of the valuation ring of $x = \infty$ in $F$ (infinite places), the value `evU P f : Kˣ` of $f$ at a place $P$ (the unique $c \in K^\times$ with $v_P(f - c) < 1$, and $1$ if there is none), `evalD f D = ∏_P evU P f ^ D(P)` and the principal divisor `PlacesK.div f`: for nonzero $f, g \in F$ whose divisors have disjoint supports, $f(\operatorname{div} g) = g(\operatorname{div} f)$ (`CupDuality.weil_recip`). The proof pushes divisors forward to $\mathbb{P}^1_K$ along $x$ (norms on the fibres of $x$) and reduces to the basic functions $(x - b)/(x - \beta)$. The declarations of each library module are copied verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module; they are definitions together with proved lemmas (no `sorry`), so that solution files can import them. The base `RPLib_F2_013` (the published flat curve library) provides places, divisors and valuations.
-- source:
--   A. Weil, reciprocity law f(div g) = g(div f) for functions on an algebraic curve; J.-P. Serre, Algebraic Groups and Class Fields (GTM 117), Ch. III (Weil reciprocity, reduction to the projective line by the norm); J. H. Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. II, exercises (Weil reciprocity)

import Mathlib
import Definitions.hex_13.hex_53.Def_RPLib_F2_013

/-!
# Weil reciprocity on a function field, library file 001

Declarations of the formalization of Weil reciprocity `f(div g) = g(div f)` for a function field `F` over an
algebraically closed field `K` (separable over `K(x)`): values of functions at places (`evU`, `evalD`), the norm on fibres of `x` and the pushforward of divisors (parts W0-W4). Each module below is copied verbatim with its own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CupDuality_WeilEv`: Weil reciprocity part W0: values of functions at places
* `S4.Def_RP_CupDuality_WeilFib1`: Weil reciprocity part W1: the norm commutes with `x ↦ c`
* `S4.Def_RP_CupDuality_WeilFib2`: Weil reciprocity part W2: the norm on a fibre is a product of values
* `S4.Def_RP_CupDuality_WeilPush`: Weil reciprocity part W3: the norm as a pushforward of divisors
* `S4.Def_RP_CupDuality_WeilRep`: Weil reciprocity part W4: polynomial denominators
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CupDuality_WeilEv =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity part W0: values of functions at places

For a function field `F / K(x)` (`K` algebraically closed where needed):
* `exists_val_sub_lt` (any Dedekind `K`-algebra with finite-dimensional principal quotients) and
  `exists_placeVal_sub_lt`: a unit `f` at a place `P` has a value `c ∈ Kˣ` with `v_P (f - c) < 1`;
* `evU P f : Kˣ` (the value; `1` when there is none), `evU_eq` (uniqueness), `evU_spec`, `evU_mul`, `evU_one`,
  `evU_algebraMap`, `evU_inl_residue` (agrees with the residue map of `Rfin`), `evU_placeEquiv` (transport);
* `evalD f D : Kˣ := ∏_P evU P f ^ D P`, `evalD_zero`, `evalD_add`, `evalD_neg`, `evalD_single`, `evalD_mul`,
  `evalD_divMap` (transport along `σ : F ≃ₐ[K] F'`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain Polynomial
open scoped WithZero

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin Rinf Place Divisor)
open RamanujanPetersson.JacComplete (placeVal placeVal_inl placeVal_inr placeVal_algebraMap placeEquiv
  placeEquiv_apply placeMap placeVal_placeMap ord_eq_neg_log divMap)

section Generic

variable {K : Type*} [Field K] [IsAlgClosed K]
variable {S F : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S] [PlacesK.FDQ K S]
  [Field F] [Algebra S F] [IsFractionRing S F] [Algebra K F] [IsScalarTower K S F]

/-- A unit at a place of a Dedekind `K`-algebra (`K` algebraically closed) has a nonzero value. -/
theorem exists_val_sub_lt (P : HeightOneSpectrum S) {f : F} (hf : P.valuation F f = 1) :
    ∃ c : K, c ≠ 0 ∧ P.valuation F (f - algebraMap K F c) < 1 := by
  obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer f hf.le
  have := PlacesK.moduleFinite_residue (K := K) P
  have := P.isPrime
  have hs : Function.Surjective (algebraMap K (S ⧸ P.asIdeal)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
  obtain ⟨α, hα⟩ := hs (Ideal.Quotient.mk P.asIdeal n)
  obtain ⟨σ, hσ⟩ := hs (Ideal.Quotient.mk P.asIdeal (d : S))
  have hvd : P.valuation F (algebraMap S F (d : S)) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
    exact d.2
  have hvn : P.valuation F (algebraMap S F n) = 1 := by rw [← hnd, map_mul, hf, hvd, one_mul]
  have hn : n ∉ P.asIdeal := by
    rw [← P.valuation_lt_one_iff_mem (K := F), hvn]; exact lt_irrefl 1
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hσ
    exact d.2 hσ
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem] at hα
    exact hn hα
  refine ⟨α / σ, div_ne_zero hα0 hσ0, ?_⟩
  have hmem : n - algebraMap K S (α / σ) * (d : S) ∈ P.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, ← hα, ← hσ, Ideal.Quotient.mk_algebraMap,
      ← map_mul, div_mul_cancel₀ α hσ0, sub_self]
  have hlt : P.valuation F (algebraMap S F (n - algebraMap K S (α / σ) * (d : S))) < 1 :=
    (P.valuation_lt_one_iff_mem (K := F) _).2 hmem
  have heq : algebraMap S F (n - algebraMap K S (α / σ) * (d : S)) =
      (f - algebraMap K F (α / σ)) * algebraMap S F (d : S) := by
    rw [map_sub, map_mul, ← hnd, ← IsScalarTower.algebraMap_apply]; ring
  rw [heq, map_mul, hvd, mul_one] at hlt
  exact hlt

end Generic

section Package

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem exists_placeVal_sub_lt [IsAlgClosed K] (P : Place K F) {f : F} (hf : placeVal P f = 1) :
    ∃ c : K, c ≠ 0 ∧ placeVal P (f - algebraMap K F c) < 1 := by
  rcases P with P | Q
  · exact exists_val_sub_lt (K := K) P hf
  · exact exists_val_sub_lt (K := K) Q hf

theorem placeVal_eq_one_of_ord (P : Place K F) {f : F} (hf : f ≠ 0) (h : P.ord f = 0) : placeVal P f = 1 := by
  have hv : placeVal P f ≠ 0 := (Valuation.ne_zero_iff _).2 hf
  rw [ord_eq_neg_log, neg_eq_zero] at h
  rw [← WithZero.exp_log hv, h, WithZero.exp_zero]

theorem eq_of_val_sub_lt (P : Place K F) {f : F} {c c' : K} (hc : placeVal P (f - algebraMap K F c) < 1)
    (hc' : placeVal P (f - algebraMap K F c') < 1) : c = c' := by
  by_contra hne
  have h1 := placeVal_algebraMap P (sub_ne_zero.2 (Ne.symm hne))
  have e : algebraMap K F (c' - c) = (f - algebraMap K F c) - (f - algebraMap K F c') := by
    rw [map_sub]; ring
  have hlt : placeVal P ((f - algebraMap K F c) - (f - algebraMap K F c')) < 1 :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc hc')
  rw [← e, h1] at hlt
  exact lt_irrefl _ hlt

open Classical in
/-- The value of `f` at a place (a unit of `K`; `1` when `f` is not a unit at `P`). -/
noncomputable def evU (P : Place K F) (f : F) : Kˣ :=
  if h : ∃ c : K, c ≠ 0 ∧ placeVal P (f - algebraMap K F c) < 1 then Units.mk0 h.choose h.choose_spec.1 else 1

theorem evU_eq (P : Place K F) {f : F} {c : K} (hc0 : c ≠ 0) (hc : placeVal P (f - algebraMap K F c) < 1) :
    (evU P f : K) = c := by
  have h : ∃ c : K, c ≠ 0 ∧ placeVal P (f - algebraMap K F c) < 1 := ⟨c, hc0, hc⟩
  rw [evU, dif_pos h, Units.val_mk0]
  exact eq_of_val_sub_lt P h.choose_spec.2 hc

theorem evU_of_not (P : Place K F) {f : F} (h : ¬ ∃ c : K, c ≠ 0 ∧ placeVal P (f - algebraMap K F c) < 1) :
    evU P f = 1 := by
  rw [evU, dif_neg h]

theorem evU_spec [IsAlgClosed K] (P : Place K F) {f : F} (hf : placeVal P f = 1) :
    placeVal P (f - algebraMap K F (evU P f : K)) < 1 := by
  obtain ⟨c, hc0, hc⟩ := exists_placeVal_sub_lt P hf
  rw [evU_eq P hc0 hc]
  exact hc

theorem evU_one (P : Place K F) : evU P (1 : F) = 1 := by
  ext
  rw [Units.val_one]
  exact evU_eq P one_ne_zero (by rw [map_one, sub_self, map_zero]; exact zero_lt_one)

theorem evU_algebraMap (P : Place K F) {c : K} (hc : c ≠ 0) : (evU P (algebraMap K F c) : K) = c :=
  evU_eq P hc (by rw [sub_self, map_zero]; exact zero_lt_one)

theorem evU_mul [IsAlgClosed K] (P : Place K F) {f g : F} (hf : placeVal P f = 1) (hg : placeVal P g = 1) :
    evU P (f * g) = evU P f * evU P g := by
  ext
  rw [Units.val_mul]
  refine evU_eq P (mul_ne_zero (evU P f).ne_zero (evU P g).ne_zero) ?_
  have e : f * g - algebraMap K F ((evU P f : K) * (evU P g : K)) =
      (f - algebraMap K F (evU P f : K)) * g + algebraMap K F (evU P f : K) * (g - algebraMap K F (evU P g : K)) := by
    rw [map_mul]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, hg, mul_one]; exact evU_spec P hf
  · rw [map_mul, placeVal_algebraMap P (evU P f).ne_zero, one_mul]; exact evU_spec P hg

theorem evU_inv [IsAlgClosed K] (P : Place K F) {f : F} (hf : placeVal P f = 1) :
    evU P f⁻¹ = (evU P f)⁻¹ := by
  have hf0 : f ≠ 0 := by rintro rfl; rw [map_zero] at hf; exact zero_ne_one hf
  have hfi : placeVal P f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h := evU_mul P hf hfi
  rw [mul_inv_cancel₀ hf0, evU_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The value at a finite place agrees with the residue map of `Rfin`. -/
theorem evU_inl_residue [IsAlgClosed K] (P : HeightOneSpectrum (Rfin K F)) {a : Rfin K F} (ha : a ∉ P.asIdeal) :
    algebraMap K (Rfin K F ⧸ P.asIdeal) (evU (Sum.inl P : Place K F) (algebraMap (Rfin K F) F a) : K) =
      Ideal.Quotient.mk P.asIdeal a := by
  have hv : placeVal (Sum.inl P : Place K F) (algebraMap (Rfin K F) F a) = 1 := by
    rw [placeVal_inl, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
    exact ha
  have hs := evU_spec (Sum.inl P : Place K F) hv
  set c : K := (evU (Sum.inl P : Place K F) (algebraMap (Rfin K F) F a) : K)
  have e : algebraMap (Rfin K F) F a - algebraMap K F c = algebraMap (Rfin K F) F (a - algebraMap K (Rfin K F) c) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
  rw [e, placeVal_inl, P.valuation_lt_one_iff_mem (K := F)] at hs
  rw [← Ideal.Quotient.mk_algebraMap, eq_comm, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact hs

section Transport

variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
  [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
  [Algebra.IsSeparable (RatFunc K) F']

theorem placeVal_placeEquiv_sub (σ : F ≃ₐ[K] F') (P : Place K F) (f : F) (c : K) :
    placeVal (placeEquiv σ P) (σ f - algebraMap K F' c) = placeVal P (f - algebraMap K F c) := by
  have e : (σ.symm : F' →+* F) (σ f - algebraMap K F' c) = f - algebraMap K F c := by
    change σ.symm (σ f - algebraMap K F' c) = _
    rw [map_sub, σ.symm_apply_apply, AlgEquiv.commutes]
  rw [placeEquiv_apply, placeVal_placeMap, Valuation.comap_apply, e]

theorem evU_placeEquiv (σ : F ≃ₐ[K] F') (P : Place K F) (f : F) :
    evU (placeEquiv σ P) (σ f) = evU P f := by
  by_cases h : ∃ c : K, c ≠ 0 ∧ placeVal P (f - algebraMap K F c) < 1
  · obtain ⟨c, hc0, hc⟩ := h
    ext
    rw [evU_eq P hc0 hc, evU_eq _ hc0 (by rw [placeVal_placeEquiv_sub]; exact hc)]
  · have h' : ¬ ∃ c : K, c ≠ 0 ∧ placeVal (placeEquiv σ P) (σ f - algebraMap K F' c) < 1 := by
      rintro ⟨c, hc0, hc⟩
      exact h ⟨c, hc0, by rwa [placeVal_placeEquiv_sub] at hc⟩
    rw [evU_of_not _ h', evU_of_not _ h]

end Transport

/-- `f` evaluated on a divisor: `∏_P evU P f ^ D P`. -/
noncomputable def evalD (f : F) (D : Divisor K F) : Kˣ := D.prod fun P n => evU P f ^ n

theorem evalD_zero (f : F) : evalD f (0 : Divisor K F) = 1 := Finsupp.prod_zero_index

theorem evalD_add (f : F) (D E : Divisor K F) : evalD f (D + E) = evalD f D * evalD f E :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

theorem evalD_neg (f : F) (D : Divisor K F) : evalD f (-D) = (evalD f D)⁻¹ := by
  have h := evalD_add f D (-D)
  rw [add_neg_cancel, evalD_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem evalD_sub (f : F) (D E : Divisor K F) : evalD f (D - E) = evalD f D * (evalD f E)⁻¹ := by
  rw [sub_eq_add_neg, evalD_add, evalD_neg]

theorem evalD_single (f : F) (P : Place K F) (n : ℤ) :
    evalD f (Finsupp.single P n : Divisor K F) = evU P f ^ n :=
  Finsupp.prod_single_index (zpow_zero _)

theorem evalD_mul [IsAlgClosed K] {f g : F} (D : Divisor K F)
    (h : ∀ P ∈ D.support, placeVal P f = 1 ∧ placeVal P g = 1) :
    evalD (f * g) D = evalD f D * evalD g D := by
  simp only [evalD, Finsupp.prod]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [evU_mul P (h P hP).1 (h P hP).2, mul_zpow]

section Transport

variable {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
  [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
  [Algebra.IsSeparable (RatFunc K) F']

theorem evalD_divMap (σ : F ≃ₐ[K] F') (f : F) (D : Divisor K F) :
    evalD (σ f) (divMap σ D) = evalD f D := by
  change (Finsupp.domCongr (placeEquiv σ) D).prod _ = _
  rw [Finsupp.domCongr_apply, Finsupp.prod_equivMapDomain]
  simp only [evU_placeEquiv]
  rfl

end Transport

end Package

end RamanujanPetersson.CupDuality

end

-- ===== S4.Def_RP_CupDuality_WeilFib1 =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity part W1: the norm commutes with `x ↦ c`

`B = Rfin K F`, free of rank `n` over `K[X]`. For `c : K`, `fibI c = (x - c) B`.
* `mk_poly_eq`: `q(x) ≡ q(c) mod (x - c)`;
* `fibBasis c`: the images of a `K[X]`-basis of `B` form a `K`-basis of `B ⧸ (x - c)`; `fibBasis_repr`;
* **`norm_fib`**: `Algebra.norm K (a mod (x - c)) = (Algebra.norm K[X] a).eval c`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin)

section Fib

variable {K : Type*} [Field K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (F) in
/-- The fibre ideal `(x - c) B`. -/
noncomputable abbrev fibI (c : K) : Ideal (Rfin K F) := Ideal.span {algebraMap K[X] (Rfin K F) (X - C c)}

theorem mk_poly_eq (c : K) (p : K[X]) :
    Ideal.Quotient.mk (fibI F c) (algebraMap K[X] (Rfin K F) p) = algebraMap K (Rfin K F ⧸ fibI F c) (p.eval c) := by
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, IsScalarTower.algebraMap_apply K K[X] (Rfin K F),
    ← map_sub, Ideal.mem_span_singleton]
  exact map_dvd _ (by simpa [Polynomial.algebraMap_eq] using X_sub_C_dvd_sub_C_eval (a := c) (p := p))

variable (F) in
/-- A `K[X]`-basis of `B`. -/
noncomputable abbrev bB : Basis (Free.ChooseBasisIndex K[X] (Rfin K F)) K[X] (Rfin K F) :=
  Free.chooseBasis K[X] (Rfin K F)

theorem mk_eq_sum (c : K) (y : Rfin K F) :
    Ideal.Quotient.mk (fibI F c) y =
      ∑ i, ((bB F).repr y i).eval c • Ideal.Quotient.mk (fibI F c) (bB F i) := by
  conv_lhs => rw [← (bB F).sum_repr y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, map_mul, mk_poly_eq]
  exact (Algebra.smul_def _ _).symm

theorem top_le_span_fib (c : K) :
    ⊤ ≤ Submodule.span K (Set.range fun i => Ideal.Quotient.mk (fibI F c) ((bB F) i)) := by
  rintro v -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [mk_eq_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem card_eq_finrank_fib (c : K) :
    Fintype.card (Free.ChooseBasisIndex K[X] (Rfin K F)) = finrank K (Rfin K F ⧸ fibI F c) := by
  rw [JacLaw.finrank_quot_poly (X_sub_C_ne_zero c), natDegree_X_sub_C, one_mul,
    Module.finrank_eq_card_chooseBasisIndex]

variable (F) in
/-- The `K`-basis of `B ⧸ (x - c)` given by the images of `bB`. -/
noncomputable def fibBasis (c : K) : Basis (Free.ChooseBasisIndex K[X] (Rfin K F)) K (Rfin K F ⧸ fibI F c) :=
  basisOfTopLeSpanOfCardEqFinrank _ (top_le_span_fib c) (card_eq_finrank_fib c)

theorem fibBasis_apply (c : K) (i : Free.ChooseBasisIndex K[X] (Rfin K F)) :
    fibBasis F c i = Ideal.Quotient.mk (fibI F c) ((bB F) i) := by
  rw [fibBasis, coe_basisOfTopLeSpanOfCardEqFinrank]

theorem fibBasis_repr (c : K) (y : Rfin K F) (i : Free.ChooseBasisIndex K[X] (Rfin K F)) :
    (fibBasis F c).repr (Ideal.Quotient.mk (fibI F c) y) i = ((bB F).repr y i).eval c := by
  have h : Ideal.Quotient.mk (fibI F c) y = ∑ j, ((bB F).repr y j).eval c • fibBasis F c j := by
    rw [mk_eq_sum]
    simp only [fibBasis_apply]
  rw [h, Basis.repr_sum_self]

/-- **The norm commutes with specialization `x ↦ c`.** -/
theorem norm_fib (c : K) (a : Rfin K F) :
    Algebra.norm K (Ideal.Quotient.mk (fibI F c) a) = (Algebra.norm K[X] a).eval c := by
  classical
  rw [Algebra.norm_eq_matrix_det (fibBasis F c), Algebra.norm_eq_matrix_det (bB F), ← coe_evalRingHom,
    RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, fibBasis_apply, ← map_mul, fibBasis_repr, coe_evalRingHom]

end Fib

end RamanujanPetersson.CupDuality

end

-- ===== S4.Def_RP_CupDuality_WeilFib2 =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity part W2: the norm on a fibre is a product of values

* `norm_prod_mk`: `N(v, w) = N v · N w` on a product of finite `K`-algebras;
* `norm_of_isNilpotent`: `v - φ` nilpotent ⇒ `N v = φ ^ dim`;
* `norm_mk_pow`, `norm_mk_prod`, `norm_mk_span` (Dedekind `S`, `FDQ K S`, `K` alg. closed): if `b ≡ φ_P mod P`
  then `N_{S/(a)/K}(b) = ∏_{P | a} φ_P ^ cnt P a`;
* **`eval_norm_eq_prod`**: on `B = Rfin K F`, `(N_{B/K[X]} b)(c) = ∏_{P | x - c} φ_P ^ cnt P (x - c)`;
  `sum_cnt_fib`: `∑_{P | x - c} cnt P (x - c) = [B : K[X]]`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin cnt)
open RamanujanPetersson.PlacesK (FDQ dq_eq_finrank dq_pow dq_asIdeal finite_cnt finrank_quot_span)

section NormGen

variable {K : Type*} [Field K]

theorem norm_prod_mk {V W : Type*} [CommRing V] [CommRing W] [Algebra K V] [Algebra K W]
    [Module.Finite K V] [Module.Finite K W] (v : V) (w : W) :
    Algebra.norm K ((v, w) : V × W) = Algebra.norm K v * Algebra.norm K w := by
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_prodMap]
  congr 1

theorem norm_of_isNilpotent {V : Type*} [CommRing V] [Algebra K V] [Module.Finite K V] {v : V} {φ : K}
    (h : IsNilpotent (v - algebraMap K V φ)) : Algebra.norm K v = φ ^ finrank K V := by
  have hn : IsNilpotent (Algebra.lmul K V v - φ • 1) := by
    have he : Algebra.lmul K V v - φ • 1 = Algebra.lmul K V (v - algebraMap K V φ) := by
      ext x; simp [Algebra.smul_def]
    rw [he]; exact h.map (Algebra.lmul K V)
  have hc := hn.charpoly_eq_X_pow_finrank
  rw [LinearMap.charpoly_sub_smul] at hc
  have hc' : (Algebra.lmul K V v).charpoly = (X - C φ) ^ finrank K V := by
    have := congrArg (fun p : K[X] => p.comp (X - C φ)) hc
    simpa [Polynomial.comp_assoc] using this
  rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, hc', coeff_zero_eq_eval_zero]
  simp only [eval_pow, eval_sub, eval_X, eval_C, zero_sub]
  rw [← mul_pow, neg_one_mul, neg_neg]

end NormGen

section Dedekind

variable {K : Type*} [Field K] [IsAlgClosed K]
variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S] [FDQ K S]

variable (K) in
theorem moduleFinite_quot {I : Ideal S} (hI : I ≠ ⊥) : Module.Finite K (S ⧸ I) := by
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have := FDQ.finite (K := K) a ha0
  have hle : Ideal.span {a} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 haI
  exact Module.Finite.of_surjective ((Ideal.Quotient.factorₐ K hle).toLinearMap)
    (Ideal.Quotient.factor_surjective hle)

theorem powIdeal_ne_bot (P : HeightOneSpectrum S) (e : ℕ) : P.asIdeal ^ e ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]; exact pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact P.ne_bot)

variable (K) in
theorem finrank_quot_pow (P : HeightOneSpectrum S) (e : ℕ) : finrank K (S ⧸ P.asIdeal ^ e) = e := by
  have h := dq_eq_finrank (K := K) (moduleFinite_quot K (powIdeal_ne_bot P e))
  rw [dq_pow P.ne_bot, dq_asIdeal, JacLaw.deg_eq_one (K := K) P] at h
  have h' : ((finrank K (S ⧸ P.asIdeal ^ e) : ℕ) : ℕ∞) = (e : ℕ∞) := by rw [← h]; simp
  exact_mod_cast h'

/-- Local factor: `b ≡ φ mod P` ⇒ `N_{(S/P^e)/K}(b) = φ ^ e`. -/
theorem norm_mk_pow {P : HeightOneSpectrum S} (e : ℕ) {b : S} {φ : K}
    (hb : b - algebraMap K S φ ∈ P.asIdeal) :
    Algebra.norm K (Ideal.Quotient.mk (P.asIdeal ^ e) b) = φ ^ e := by
  have := moduleFinite_quot K (powIdeal_ne_bot P e)
  rw [norm_of_isNilpotent (φ := φ) ⟨e, ?_⟩, finrank_quot_pow K]
  rw [← Ideal.Quotient.mk_algebraMap, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow hb e

variable (K) in
/-- Binary CRT as a `K`-algebra equivalence. -/
noncomputable def crtK (I J : Ideal S) (h : IsCoprime I J) : (S ⧸ I * J) ≃ₐ[K] (S ⧸ I) × (S ⧸ J) :=
  AlgEquiv.ofRingEquiv (f := Ideal.quotientMulEquivQuotientProd I J h) fun _ => Prod.ext rfl rfl

theorem crtK_mk (I J : Ideal S) (h : IsCoprime I J) (b : S) :
    crtK K I J h (Ideal.Quotient.mk _ b) = (Ideal.Quotient.mk I b, Ideal.Quotient.mk J b) := rfl

theorem prod_pow_ne_bot (s : Finset (HeightOneSpectrum S)) (e : HeightOneSpectrum S → ℕ) :
    (∏ P ∈ s, P.asIdeal ^ e P) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot, Finset.prod_ne_zero_iff]
  intro P _; rw [Ideal.zero_eq_bot]; exact powIdeal_ne_bot P (e P)

/-- CRT product: `b ≡ φ_P mod P` for `P ∈ s` ⇒ `N_{(S/∏ P^e_P)/K}(b) = ∏ φ_P ^ e_P`. -/
theorem norm_mk_prod (s : Finset (HeightOneSpectrum S)) (e : HeightOneSpectrum S → ℕ) {b : S}
    (φ : HeightOneSpectrum S → K) (hb : ∀ P ∈ s, b - algebraMap K S (φ P) ∈ P.asIdeal) :
    Algebra.norm K (Ideal.Quotient.mk (∏ P ∈ s, P.asIdeal ^ e P) b) = ∏ P ∈ s, φ P ^ e P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (∏ P ∈ (∅ : Finset (HeightOneSpectrum S)), P.asIdeal ^ e P) = ⊤ := by
      rw [Finset.prod_empty, Ideal.one_eq_top]
    have := moduleFinite_quot K (I := ∏ P ∈ (∅ : Finset (HeightOneSpectrum S)), P.asIdeal ^ e P)
      (by rw [h1]; exact top_ne_bot)
    rw [norm_of_isNilpotent (φ := (1 : K)) ⟨1, ?_⟩, one_pow, Finset.prod_empty]
    rw [pow_one, ← Ideal.Quotient.mk_algebraMap, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, h1]
    exact Submodule.mem_top
  | @insert Q s hQ ih =>
    rw [Finset.prod_insert hQ, Finset.prod_insert hQ]
    have hcop : IsCoprime (Q.asIdeal ^ e Q) (∏ P ∈ s, P.asIdeal ^ e P) :=
      IsCoprime.prod_right fun P hP =>
        HeightOneSpectrum.isCoprime_pow_of_ne Q P (by rintro rfl; exact hQ hP) _ _
    have := moduleFinite_quot K (powIdeal_ne_bot Q (e Q))
    have := moduleFinite_quot K (prod_pow_ne_bot s e)
    rw [← Algebra.norm_eq_of_algEquiv (crtK K _ _ hcop), crtK_mk, norm_prod_mk,
      norm_mk_pow _ (hb Q (Finset.mem_insert_self _ _)),
      ih fun P hP => hb P (Finset.mem_insert_of_mem hP)]

theorem span_eq_prod {a : S} (ha : a ≠ 0) :
    Ideal.span {a} = ∏ P ∈ (finite_cnt ha).toFinset, P.asIdeal ^ cnt P a := by
  have hI : Ideal.span {a} ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hfac := Ideal.finprod_heightOneSpectrum_factorization hI
  rw [finprod_eq_prod_of_mulSupport_subset (s := (finite_cnt ha).toFinset)] at hfac
  · conv_lhs => rw [← hfac]
    rfl
  · intro P hP
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    intro h0
    apply hP
    simp [HeightOneSpectrum.maxPowDividing, cnt] at h0 ⊢
    simp [h0]

/-- `N_{(S/(a))/K}(b) = ∏_{P | a} φ_P ^ cnt P a` when `b ≡ φ_P mod P` for every `P | a`. -/
theorem norm_mk_span {a : S} (ha : a ≠ 0) (b : S) (φ : HeightOneSpectrum S → K)
    (hb : ∀ P ∈ (finite_cnt ha).toFinset, b - algebraMap K S (φ P) ∈ P.asIdeal) :
    Algebra.norm K (Ideal.Quotient.mk (Ideal.span {a}) b) =
      ∏ P ∈ (finite_cnt ha).toFinset, φ P ^ cnt P a := by
  rw [← norm_mk_prod _ _ φ hb, ← Algebra.norm_eq_of_algEquiv (Ideal.quotientEquivAlgOfEq K (span_eq_prod ha)),
    Ideal.quotientEquivAlgOfEq_mk]

end Dedekind

section Fibre

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (F) in
theorem xc_ne_zero (c : K) : algebraMap K[X] (Rfin K F) (X - C c) ≠ 0 :=
  (map_ne_zero_iff _ JacLaw.algebraMap_poly_injective).2 (X_sub_C_ne_zero c)

/-- **F1**: `(N_{B/K[X]} b)(c) = ∏_{P | x - c} φ_P ^ e_P` when `b ≡ φ_P mod P` for every `P | x - c`. -/
theorem eval_norm_eq_prod (c : K) (b : Rfin K F) (φ : HeightOneSpectrum (Rfin K F) → K)
    (hb : ∀ P ∈ (finite_cnt (xc_ne_zero F c)).toFinset, b - algebraMap K _ (φ P) ∈ P.asIdeal) :
    (Algebra.norm K[X] b).eval c =
      ∏ P ∈ (finite_cnt (xc_ne_zero F c)).toFinset, φ P ^ cnt P (algebraMap K[X] (Rfin K F) (X - C c)) := by
  rw [← norm_fib, ← norm_mk_span (xc_ne_zero F c) b φ hb]

/-- `∑_{P | x - c} e_P = [B : K[X]]`. -/
theorem sum_cnt_fib (c : K) :
    ∑ P ∈ (finite_cnt (xc_ne_zero F c)).toFinset, cnt P (algebraMap K[X] (Rfin K F) (X - C c)) =
      finrank K[X] (Rfin K F) := by
  have h := finrank_quot_span (K := K) (xc_ne_zero F c)
  rw [JacLaw.finrank_quot_poly (X_sub_C_ne_zero c), natDegree_X_sub_C, one_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [JacLaw.deg_eq_one (K := K) P, mul_one]

end Fibre

end RamanujanPetersson.CupDuality

end

-- ===== S4.Def_RP_CupDuality_WeilPush =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity part W3: the norm as a pushforward of divisors

* `res K P b : K`: the residue of `b` at a degree-one place (`K` alg. closed); `res_spec`, `res_unique`;
  `eval_norm_eq_prod_res`: `(N b)(c) = ∏_{P | x - c} res P b ^ e_P` (W2 with `φ = res`);
* `xval P = res P x`; `relNorm_eq_span`: `relNorm_{B/K[X]} P = (X - x(P))` (by counting `∑ e_P = n`);
* **`norm_associated`**: `N_{B/K[X]} a ~ ∏_{P | a} (X - x(P)) ^ cnt P a`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin cnt)
open RamanujanPetersson.PlacesK (FDQ finite_cnt moduleFinite_residue)

section Res

variable {K : Type*} [Field K] [IsAlgClosed K]
variable {S : Type*} [CommRing S] [IsDedekindDomain S] [Algebra K S] [FDQ K S]

theorem exists_res (P : HeightOneSpectrum S) (b : S) : ∃ c : K, b - algebraMap K S c ∈ P.asIdeal := by
  have := moduleFinite_residue (K := K) P
  have := P.isPrime
  have hs : Function.Surjective (algebraMap K (S ⧸ P.asIdeal)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2
  obtain ⟨c, hc⟩ := hs (Ideal.Quotient.mk _ b)
  refine ⟨c, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_algebraMap, hc, sub_self]

variable (K) in
/-- The residue of `b` at `P`, as an element of `K`. -/
noncomputable def res (P : HeightOneSpectrum S) (b : S) : K := (exists_res P b).choose

theorem res_spec (P : HeightOneSpectrum S) (b : S) : b - algebraMap K S (res K P b) ∈ P.asIdeal :=
  (exists_res P b).choose_spec

theorem res_unique {P : HeightOneSpectrum S} {b : S} {c : K} (h : b - algebraMap K S c ∈ P.asIdeal) :
    res K P b = c := by
  have h2 := res_spec (K := K) P b
  have h3 : algebraMap K S (c - res K P b) ∈ P.asIdeal := by
    have := Ideal.sub_mem _ h2 h
    rw [map_sub]; convert this using 1; ring
  by_contra hne
  have hu : IsUnit (algebraMap K S (c - res K P b)) :=
    (IsUnit.mk0 _ (sub_ne_zero.2 (Ne.symm hne))).map _
  exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h3 hu)

theorem cnt_ne_zero_iff' (P : HeightOneSpectrum S) {b : S} (hb : b ≠ 0) :
    cnt P b ≠ 0 ↔ b ∈ P.asIdeal := by
  rw [Places.cnt, Associates.count_ne_zero_iff_dvd
    (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]) P.irreducible, Ideal.dvd_span_singleton]

end Res

section Push

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- **F1** with residues: `(N b)(c) = ∏_{P | x - c} res P b ^ e_P`. -/
theorem eval_norm_eq_prod_res (c : K) (b : Rfin K F) :
    (Algebra.norm K[X] b).eval c =
      ∏ P ∈ (finite_cnt (xc_ne_zero F c)).toFinset,
        res K P b ^ cnt P (algebraMap K[X] (Rfin K F) (X - C c)) :=
  eval_norm_eq_prod c b (fun P => res K P b) fun P _ => res_spec P b

/-- The `x`-coordinate of a finite place. -/
noncomputable def xval (P : HeightOneSpectrum (Rfin K F)) : K := res K P (algebraMap K[X] (Rfin K F) X)

theorem xc_mem (P : HeightOneSpectrum (Rfin K F)) :
    algebraMap K[X] (Rfin K F) (X - C (xval P)) ∈ P.asIdeal := by
  have h := res_spec (K := K) P (algebraMap K[X] (Rfin K F) X)
  rwa [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem comap_eq {Q : HeightOneSpectrum (Rfin K F)} {c : K}
    (hc : algebraMap K[X] (Rfin K F) (X - C c) ∈ Q.asIdeal) :
    Q.asIdeal.comap (algebraMap K[X] (Rfin K F)) = Ideal.span {X - C c} := by
  have hmax : (Ideal.span {X - C c} : Ideal K[X]).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C c)
  have := Q.isPrime
  have hpr : (Q.asIdeal.comap (algebraMap K[X] (Rfin K F))).IsPrime := inferInstance
  exact (hmax.eq_of_le hpr.ne_top ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_comap.2 hc))).symm

theorem relNorm_pow {Q : HeightOneSpectrum (Rfin K F)} {c : K}
    (hc : algebraMap K[X] (Rfin K F) (X - C c) ∈ Q.asIdeal) :
    ∃ s, 1 ≤ s ∧ Ideal.relNorm K[X] Q.asIdeal = Ideal.span {X - C c} ^ s := by
  have hcomap := comap_eq hc
  have : Q.asIdeal.LiesOver (Ideal.span {X - C c}) := ⟨hcomap.symm⟩
  have : (Ideal.span {X - C c} : Ideal K[X]).IsPrime :=
    (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X_sub_C c)).isPrime
  obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime Q.asIdeal (Ideal.span {X - C c})
  refine ⟨s, Nat.one_le_iff_ne_zero.2 fun h0 => ?_, hs⟩
  have hle := Ideal.relNorm_le_comap K[X] Q.asIdeal
  rw [hs, h0, pow_zero, Ideal.one_eq_top, hcomap, top_le_iff, Ideal.span_singleton_eq_top] at hle
  exact not_isUnit_X_sub_C c hle

/-- `relNorm_{B/K[X]} P = (X - c)` for every place `P` over `c`. -/
theorem relNorm_eq_span (P : HeightOneSpectrum (Rfin K F)) {c : K}
    (hc : algebraMap K[X] (Rfin K F) (X - C c) ∈ P.asIdeal) :
    Ideal.relNorm K[X] P.asIdeal = Ideal.span {X - C c} := by
  classical
  have key : ∀ Q : HeightOneSpectrum (Rfin K F), algebraMap K[X] (Rfin K F) (X - C c) ∈ Q.asIdeal →
      ∃ s, 1 ≤ s ∧ Ideal.relNorm K[X] Q.asIdeal = Ideal.span {X - C c} ^ s := fun Q hQ => relNorm_pow hQ
  choose! s hs1 hs using key
  have hmemT : ∀ Q ∈ (finite_cnt (xc_ne_zero F c)).toFinset,
      algebraMap K[X] (Rfin K F) (X - C c) ∈ Q.asIdeal := fun Q hQ =>
    (cnt_ne_zero_iff' Q (xc_ne_zero F c)).1 (by simpa using hQ)
  have h1 : Ideal.relNorm K[X] (Ideal.span {algebraMap K[X] (Rfin K F) (X - C c)}) =
      Ideal.span {X - C c} ^ finrank K[X] (Rfin K F) := by
    rw [← Ideal.relNorm_algebraMap (Rfin K F), Ideal.map_span, Set.image_singleton]
  have h2 : Ideal.relNorm K[X] (Ideal.span {algebraMap K[X] (Rfin K F) (X - C c)}) =
      Ideal.span {X - C c} ^ ∑ Q ∈ (finite_cnt (xc_ne_zero F c)).toFinset,
        s Q * cnt Q (algebraMap K[X] (Rfin K F) (X - C c)) := by
    rw [span_eq_prod (xc_ne_zero F c), map_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun Q hQ => ?_
    rw [map_pow, hs Q (hmemT Q hQ), ← pow_mul]
  have hp0 : (Ideal.span {X - C c} : Ideal K[X]) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact X_sub_C_ne_zero c
  have hp1 : (Ideal.span {X - C c} : Ideal K[X]) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]; exact not_isUnit_X_sub_C c
  have hn := (Ideal.pow_right_strictAnti _ hp0 hp1).injective (h1.symm.trans h2)
  have hall := (Finset.sum_eq_sum_iff_of_le (s := (finite_cnt (xc_ne_zero F c)).toFinset)
    (f := fun Q => cnt Q (algebraMap K[X] (Rfin K F) (X - C c)))
    (g := fun Q => s Q * cnt Q (algebraMap K[X] (Rfin K F) (X - C c)))
    fun Q hQ => Nat.le_mul_of_pos_left _ (hs1 Q (hmemT Q hQ))).1 ((sum_cnt_fib (F := F) c).trans hn)
  have hcnt : cnt P (algebraMap K[X] (Rfin K F) (X - C c)) ≠ 0 :=
    (cnt_ne_zero_iff' P (xc_ne_zero F c)).2 hc
  have hPT : P ∈ (finite_cnt (xc_ne_zero F c)).toFinset := by simpa using hcnt
  have hP := hall P hPT
  have hsP : s P = 1 :=
    Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hcnt) (hP.symm.trans (one_mul _).symm)
  rw [hs P hc, hsP, pow_one]

/-- **W3**: `N_{B/K[X]} a ~ ∏_{P | a} (X - x(P)) ^ cnt P a`. -/
theorem norm_associated {a : Rfin K F} (ha : a ≠ 0) :
    Associated (Algebra.norm K[X] a)
      (∏ P ∈ (finite_cnt ha).toFinset, (X - C (xval P)) ^ cnt P a) := by
  rw [← Ideal.span_singleton_eq_span_singleton, ← Ideal.prod_span_singleton]
  have hN : Algebra.norm K[X] a = Algebra.intNorm K[X] (Rfin K F) a := by rw [Algebra.intNorm_eq_norm]
  rw [hN, ← Ideal.relNorm_singleton (R := K[X]) a, span_eq_prod ha, map_prod]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [map_pow, relNorm_eq_span P (xc_mem P), Ideal.span_singleton_pow]

end Push

end RamanujanPetersson.CupDuality

end

-- ===== S4.Def_RP_CupDuality_WeilRep =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity part W4: polynomial denominators

* `val_poly_le_one`, `val_xsub_eq_one`: polynomials in `x` are integral at finite places, and `x - b` is a unit
  at every finite place `P` with `x(P) ≠ b`;
* `exists_poly_mul_mem`: every `f ∈ F` has a polynomial multiple `q(x) f ∈ B = Rfin K F` with `q ≠ 0`;
* **`exists_poly_rep`**: if `f` is a unit at every finite place over a finite set `Bs ⊆ K`, the denominator
  can be chosen with `q(b) ≠ 0` for all `b ∈ Bs` (minimal degree).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin cnt)

section Rep

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem val_poly_le_one (P : HeightOneSpectrum (Rfin K F)) (q : K[X]) :
    P.valuation F (algebraMap K[X] F q) ≤ 1 := by
  rw [IsScalarTower.algebraMap_apply K[X] (Rfin K F) F]; exact P.valuation_le_one _

theorem xsub_notMem {P : HeightOneSpectrum (Rfin K F)} {b : K} (hb : xval P ≠ b) :
    algebraMap K[X] (Rfin K F) (X - C b) ∉ P.asIdeal := by
  intro h
  rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h
  exact hb (res_unique h)

theorem val_xsub_eq_one {P : HeightOneSpectrum (Rfin K F)} {b : K} (hb : xval P ≠ b) :
    P.valuation F (algebraMap K[X] F (X - C b)) = 1 := by
  have hnm := xsub_notMem hb
  rw [IsScalarTower.algebraMap_apply K[X] (Rfin K F) F]
  exact le_antisymm (P.valuation_le_one _) (not_lt.1 fun h => hnm ((P.valuation_lt_one_iff_mem _).1 h))

theorem exists_poly_mul_mem (f : F) :
    ∃ q : K[X], q ≠ 0 ∧ ∃ a : Rfin K F, algebraMap (Rfin K F) F a = algebraMap K[X] F q * f := by
  obtain ⟨y, hy0, hy⟩ := exists_integral_multiples K[X] (RatFunc K) ({f} : Finset F)
  have hi := hy f (Finset.mem_singleton_self f)
  refine ⟨y, hy0, ⟨y • f, hi⟩, ?_⟩
  show y • f = _
  exact Algebra.smul_def y f

/-- **W4**: a polynomial denominator avoiding the finite set `Bs` of `x`-values where `f` is a unit. -/
theorem exists_poly_rep (f : F) (Bs : Finset K)
    (hu : ∀ P : HeightOneSpectrum (Rfin K F), xval P ∈ Bs → P.valuation F f = 1) :
    ∃ q : K[X], q ≠ 0 ∧ (∀ b ∈ Bs, q.eval b ≠ 0) ∧
      ∃ a : Rfin K F, algebraMap (Rfin K F) F a = algebraMap K[X] F q * f := by
  classical
  have hex : ∃ n, ∃ q : K[X], q ≠ 0 ∧ q.natDegree = n ∧
      ∃ a : Rfin K F, algebraMap (Rfin K F) F a = algebraMap K[X] F q * f := by
    obtain ⟨q, hq, a, ha⟩ := exists_poly_mul_mem (K := K) f
    exact ⟨_, q, hq, rfl, a, ha⟩
  obtain ⟨q, hq, hdeg, a, ha⟩ := Nat.find_spec hex
  refine ⟨q, hq, fun b hb hqb => ?_, a, ha⟩
  obtain ⟨q1, rfl⟩ := Polynomial.dvd_iff_isRoot.2 hqb
  have hq1 : q1 ≠ 0 := right_ne_zero_of_mul hq
  have hval : ∀ P : HeightOneSpectrum (Rfin K F), P.valuation F (algebraMap K[X] F q1 * f) ≤ 1 := by
    intro P
    by_cases hP : xval P = b
    · rw [map_mul, hu P (by rw [hP]; exact hb), mul_one]; exact val_poly_le_one P q1
    · have h1 := val_xsub_eq_one (F := F) hP
      have h2 : P.valuation F (algebraMap (Rfin K F) F a) ≤ 1 := P.valuation_le_one _
      have e : algebraMap K[X] F ((X - C b) * q1) * f =
          algebraMap K[X] F (X - C b) * (algebraMap K[X] F q1 * f) := by rw [map_mul, mul_assoc]
      rw [ha, e, map_mul, h1, one_mul] at h2
      exact h2
  obtain ⟨a1, ha1⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Rfin K F) F _ hval
  have hmin := Nat.find_min' hex ⟨q1, hq1, rfl, a1, ha1⟩
  rw [← hdeg, natDegree_mul (X_sub_C_ne_zero b) hq1, natDegree_X_sub_C] at hmin
  omega

end Rep

end RamanujanPetersson.CupDuality

end


