-- Prove2me | Definitions.hex_0c.hex_38.Def_RPLib_FX_WeilRec_002
-- name    : RPLib_FX_WeilRec_002
-- status  : Definition
-- author  : @Nickrobbins95
-- created : 2026-12-09T14:04:36.901249+00:00
-- url     : https://prove2.me/theorems/0c38cd5f-72a3-5a5f-a141-6719d2d47241
-- title:
--   Weil reciprocity on a function field over an algebraically closed field, library file 002
-- statement:
--   File 002 of the library for Weil reciprocity on a function field over an algebraically closed field: declarations from the following library modules, in dependency order.
--
--   * `S4.Def_RP_CupDuality_WeilBasA`: Weil reciprocity part W6a: the basic function `(x - b)/(x - β)`
--   * `S4.Def_RP_CupDuality_WeilBasB`: Weil reciprocity part W6b: the basic case
--   * `S4.Def_RP_CupDuality_WeilSep`: Weil reciprocity parts W7 and W8: the general (disjoint) case
--
--   **Formalization note.** One file of a library formalizing Weil reciprocity on a function field: for $K$ an algebraically closed field and $F$ a finite separable extension of $K(x)$ (`FunctionField K F`, `Algebra.IsSeparable (RatFunc K) F`), with places `Places.Place K F` = the height-one primes of the integral closure of $K[x]$ in $F$ (finite places) together with those of the integral closure of the valuation ring of $x = \infty$ in $F$ (infinite places), the value `evU P f : Kˣ` of $f$ at a place $P$ (the unique $c \in K^\times$ with $v_P(f - c) < 1$, and $1$ if there is none), `evalD f D = ∏_P evU P f ^ D(P)` and the principal divisor `PlacesK.div f`: for nonzero $f, g \in F$ whose divisors have disjoint supports, $f(\operatorname{div} g) = g(\operatorname{div} f)$ (`CupDuality.weil_recip`). The proof pushes divisors forward to $\mathbb{P}^1_K$ along $x$ (norms on the fibres of $x$) and reduces to the basic functions $(x - b)/(x - \beta)$. The declarations of each library module are copied verbatim (with that module's own `namespace` / `open` / `variable` lines) inside one `section` ... `end` per module; they are definitions together with proved lemmas (no `sorry`), so that solution files can import them. The base `RPLib_F2_013` (the published flat curve library) provides places, divisors and valuations.
-- source:
--   A. Weil, reciprocity law f(div g) = g(div f) for functions on an algebraic curve; J.-P. Serre, Algebraic Groups and Class Fields (GTM 117), Ch. III (Weil reciprocity, reduction to the projective line by the norm); J. H. Silverman, The Arithmetic of Elliptic Curves (GTM 106), Ch. II, exercises (Weil reciprocity)

import Mathlib
import Definitions.hex_60.hex_bf.Def_RPLib_FX_WeilRec_001

/-!
# Weil reciprocity on a function field, library file 002

Declarations of the formalization of Weil reciprocity `f(div g) = g(div f)` for a function field `F` over an
algebraically closed field `K` (separable over `K(x)`): the basic functions `(x - b)/(x - β)`, the basic case and the general disjoint case `weil_recip` (parts W6-W8). Each module below is copied verbatim with its own
`namespace` / `open` / `variable` lines, inside its own `section` ... `end`:

* `S4.Def_RP_CupDuality_WeilBasA`: Weil reciprocity part W6a: the basic function `(x - b)/(x - β)`
* `S4.Def_RP_CupDuality_WeilBasB`: Weil reciprocity part W6b: the basic case
* `S4.Def_RP_CupDuality_WeilSep`: Weil reciprocity parts W7 and W8: the general (disjoint) case
-/

set_option autoImplicit false

-- ===== S4.Def_RP_CupDuality_WeilBasA =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity part W6a: the basic function `(x - b)/(x - β)`

`hB F b β = (x - b)/(x - β)`. Values: `evU_inr_hB` (`= 1` at infinite places), `evU_inl_hB`
(`= (x(P) - b)/(x(P) - β)`), `evU_inl_alg` (`a(P) = res P a` for `a ∈ B` a unit at `P`).
Divisors: `div_hB`, `divS_inf_xs` (`x - b`, `x - β` agree at infinity), `evalD_div_eq` (finite × infinite).
**`lhs_alg`**: `evalD a (div hB) = N(a)(b) / N(a)(β)` for `a ∈ B` prime to the places over `b, β`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin Rinf Place Divisor cnt)
open RamanujanPetersson.PlacesK (divS divS_apply finite_cnt)
open RamanujanPetersson.JacComplete (placeVal placeVal_inl placeVal_inr placeVal_algebraMap
  placeVal_le_one_of_isIntegral one_lt_placeVal_inr_x ord_eq_neg_log)

theorem aux_id {L : Type*} [Field L] (y b β t : L) (h1 : y - β ≠ 0) (h2 : t - β ≠ 0) :
    (y - b) / (y - β) - (t - b) / (t - β) = (b - β) / (t - β) * (y - t) / (y - β) := by
  field_simp
  ring

section BasA

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

variable (F) in
/-- The basic function `(x - b)/(x - β)`. -/
noncomputable def hB (b β : K) : F := algebraMap K[X] F (X - C b) / algebraMap K[X] F (X - C β)

theorem xs_eq (b : K) : algebraMap K[X] F (X - C b) = algebraMap K[X] F X - algebraMap K F b := by
  rw [map_sub, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem xs_eq_rfin (b : K) : algebraMap K[X] F (X - C b) =
    algebraMap (Rfin K F) F (algebraMap K[X] (Rfin K F) (X - C b)) :=
  IsScalarTower.algebraMap_apply _ _ _ _

theorem poly_ne_zero {q : K[X]} (hq : q ≠ 0) : algebraMap K[X] F q ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) F]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 hq)

theorem val_eq_one_of_notMem (P : HeightOneSpectrum (Rfin K F)) {r : Rfin K F} (h : r ∉ P.asIdeal) :
    P.valuation F (algebraMap (Rfin K F) F r) = 1 :=
  le_antisymm (P.valuation_le_one _) (not_lt.1 fun h' => h ((P.valuation_lt_one_iff_mem _).1 h'))

theorem val_inr_xs (Q : HeightOneSpectrum (Rinf K F)) (b : K) :
    placeVal (Sum.inr Q : Place K F) (algebraMap K[X] F (X - C b)) =
      placeVal (Sum.inr Q : Place K F) (algebraMap K[X] F X) := by
  rw [xs_eq]
  refine (placeVal (Sum.inr Q : Place K F)).map_sub_eq_of_lt_left
    (lt_of_le_of_lt ?_ (one_lt_placeVal_inr_x Q))
  exact placeVal_le_one_of_isIntegral _ isIntegral_algebraMap

theorem evU_inr_hB (Q : HeightOneSpectrum (Rinf K F)) {b β : K} (hbβ : b ≠ β) :
    evU (Sum.inr Q : Place K F) (hB F b β) = 1 := by
  ext
  rw [Units.val_one]
  refine evU_eq _ one_ne_zero ?_
  have e : hB F b β - algebraMap K F 1 = algebraMap K F (β - b) / algebraMap K[X] F (X - C β) := by
    rw [map_one, hB, div_sub_one (poly_ne_zero (X_sub_C_ne_zero β)), xs_eq, xs_eq, map_sub]
    congr 1; ring
  have hgt := one_lt_placeVal_inr_x (F := F) Q
  rw [← val_inr_xs Q β] at hgt
  rw [e, map_div₀, placeVal_algebraMap _ (sub_ne_zero.2 hbβ.symm), one_div]
  exact (inv_lt_one₀ (lt_trans zero_lt_one hgt)).2 hgt

theorem evU_inl_hB (P : HeightOneSpectrum (Rfin K F)) {b β : K} (hbβ : b ≠ β) (hb : xval P ≠ b)
    (hβ : xval P ≠ β) :
    (evU (Sum.inl P : Place K F) (hB F b β) : K) = (xval P - b) / (xval P - β) := by
  have ht : xval P - β ≠ 0 := sub_ne_zero.2 hβ
  refine evU_eq _ (div_ne_zero (sub_ne_zero.2 hb) ht) ?_
  have hy : algebraMap K[X] F X - algebraMap K F β ≠ 0 := by
    rw [← xs_eq]; exact poly_ne_zero (X_sub_C_ne_zero β)
  have hT : algebraMap K F (xval P) - algebraMap K F β ≠ 0 := by
    rw [← map_sub]; exact (_root_.map_ne_zero _).2 ht
  have e : hB F b β - algebraMap K F ((xval P - b) / (xval P - β)) =
      algebraMap K F ((b - β) / (xval P - β)) * algebraMap K[X] F (X - C (xval P)) /
        algebraMap K[X] F (X - C β) := by
    rw [hB, xs_eq, xs_eq, xs_eq, map_div₀, map_div₀, map_sub, map_sub, map_sub,
      aux_id _ _ _ _ hy hT]
  rw [e, map_div₀, map_mul, placeVal_algebraMap _ (div_ne_zero (sub_ne_zero.2 hbβ) ht), one_mul,
    placeVal_inl, val_xsub_eq_one hβ, div_one, xs_eq_rfin]
  exact (P.valuation_lt_one_iff_mem _).2 (xc_mem P)

theorem evU_inl_alg (P : HeightOneSpectrum (Rfin K F)) {a : Rfin K F} (ha : a ∉ P.asIdeal) :
    (evU (Sum.inl P : Place K F) (algebraMap (Rfin K F) F a) : K) = res K P a := by
  have h0 : res K P a ≠ 0 := by
    intro h
    have := res_spec (K := K) P a
    rw [h, map_zero, sub_zero] at this
    exact ha this
  refine evU_eq _ h0 ?_
  rw [placeVal_inl, IsScalarTower.algebraMap_apply K (Rfin K F) F, ← map_sub]
  exact (P.valuation_lt_one_iff_mem _).2 (res_spec P a)

theorem evalD_div_eq (f h : F) : evalD f (PlacesK.div h : Divisor K F) =
    ((divS (Rfin K F) h).prod fun P n => evU (Sum.inl P : Place K F) f ^ n) *
    ((divS (Rinf K F) h).prod fun Q n => evU (Sum.inr Q : Place K F) f ^ n) := by
  rw [evalD, PlacesK.div, Finsupp.prod_sumElim]
  rfl

theorem divS_inf_xs (b β : K) : divS (Rinf K F) (algebraMap K[X] F (X - C b)) =
    divS (Rinf K F) (algebraMap K[X] F (X - C β)) := by
  ext Q
  rw [divS_apply, divS_apply]
  have h1 := ord_eq_neg_log (Sum.inr Q : Place K F) (algebraMap K[X] F (X - C b))
  have h2 := ord_eq_neg_log (Sum.inr Q : Place K F) (algebraMap K[X] F (X - C β))
  rw [val_inr_xs] at h1 h2
  exact h1.trans h2.symm

theorem div_hB (b β : K) : (PlacesK.div (hB F b β) : Divisor K F) =
    PlacesK.div (algebraMap K[X] F (X - C b)) - PlacesK.div (algebraMap K[X] F (X - C β)) :=
  PlacesK.div_div (poly_ne_zero (X_sub_C_ne_zero b)) (poly_ne_zero (X_sub_C_ne_zero β))

/-- The finite part of `evalD a (div (x - b))` is `N(a)(b)`. -/
theorem fin_prod_xs {a : Rfin K F} (b : K)
    (ha : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b → a ∉ P.asIdeal) :
    (((divS (Rfin K F) (algebraMap K[X] F (X - C b))).prod fun P n =>
      evU (Sum.inl P : Place K F) (algebraMap (Rfin K F) F a) ^ n : Kˣ) : K) =
      (Algebra.norm K[X] a).eval b := by
  classical
  rw [eval_norm_eq_prod_res, Finsupp.prod_of_support_subset _
    (s := (finite_cnt (xc_ne_zero F b)).toFinset) ?_ _ (fun _ _ => zpow_zero _), Units.coe_prod]
  · refine Finset.prod_congr rfl fun P hP => ?_
    have hc : cnt P (algebraMap K[X] (Rfin K F) (X - C b)) ≠ 0 := by simpa using hP
    have hmem := (cnt_ne_zero_iff' P (xc_ne_zero F b)).1 hc
    have hx : xval P = b := by
      by_contra h
      exact xsub_notMem h hmem
    rw [Units.val_zpow_eq_zpow_val, evU_inl_alg P (ha P hx), divS_apply, xs_eq_rfin,
      PlacesK.ord_algebraMap P (xc_ne_zero F b), zpow_natCast]
  · intro P hP
    rw [Finsupp.mem_support_iff, divS_apply, xs_eq_rfin, PlacesK.ord_algebraMap P (xc_ne_zero F b)] at hP
    simpa using hP

/-- **W6a, left side**: `evalD a (div ((x-b)/(x-β))) = N(a)(b) / N(a)(β)`. -/
theorem lhs_alg {a : Rfin K F} {b β : K}
    (ha : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b ∨ xval P = β → a ∉ P.asIdeal) :
    ((evalD (algebraMap (Rfin K F) F a) (PlacesK.div (hB F b β)) : Kˣ) : K) =
      (Algebra.norm K[X] a).eval b / (Algebra.norm K[X] a).eval β := by
  rw [div_hB, evalD_sub, evalD_div_eq, evalD_div_eq, divS_inf_xs b β, ← div_eq_mul_inv,
    mul_div_mul_right_eq_div, Units.val_div_eq_div_val, fin_prod_xs b fun P h => ha P (Or.inl h),
    fin_prod_xs β fun P h => ha P (Or.inr h)]

end BasA

end RamanujanPetersson.CupDuality

end

-- ===== S4.Def_RP_CupDuality_WeilBasB =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity part W6b: the basic case

* `rhs_alg`: `evalD ((x-b)/(x-β)) (div a) = N(a)(b) / N(a)(β)` (via `norm_associated`), `weil_alg` (`a ∈ B`);
* `res_poly`, `poly_notMem`, `placeVal_hB_eq_one`, `supp_hB` (`div hB` lives over `b` and `β`);
* **`weil_basic`**: if `f ≠ 0` is a unit at every finite place over `b` or `β` (`b ≠ β`), then
  `evalD f (div ((x-b)/(x-β))) = evalD ((x-b)/(x-β)) (div f)` (no condition at the infinite places).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module IsDedekindDomain

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin Rinf Place Divisor cnt)
open RamanujanPetersson.PlacesK (divS divS_apply finite_cnt)
open RamanujanPetersson.JacComplete (placeVal placeVal_inl placeVal_inr ord_eq_neg_log)

section BasB

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

/-- **W6a, right side**: `evalD ((x-b)/(x-β)) (div a) = N(a)(b) / N(a)(β)`. -/
theorem rhs_alg {a : Rfin K F} (ha0 : a ≠ 0) {b β : K} (hbβ : b ≠ β)
    (ha : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b ∨ xval P = β → a ∉ P.asIdeal) :
    ((evalD (hB F b β) ((PlacesK.div (algebraMap (Rfin K F) F a) : Divisor K F)) : Kˣ) : K) =
      (Algebra.norm K[X] a).eval b / (Algebra.norm K[X] a).eval β := by
  classical
  have hinf : ((divS (Rinf K F) (algebraMap (Rfin K F) F a)).prod fun Q n =>
      evU (Sum.inr Q : Place K F) (hB F b β) ^ n) = 1 :=
    Finset.prod_eq_one fun Q _ => by simp only [evU_inr_hB Q hbβ, one_zpow]
  rw [evalD_div_eq, hinf, mul_one, Finsupp.prod_of_support_subset _
    (s := (finite_cnt ha0).toFinset) ?_ _ (fun _ _ => zpow_zero _), Units.coe_prod]
  · have hterm : ∀ P ∈ (finite_cnt ha0).toFinset,
        ((evU (Sum.inl P : Place K F) (hB F b β) ^ divS (Rfin K F) (algebraMap (Rfin K F) F a) P : Kˣ) : K) =
          ((xval P - b) / (xval P - β)) ^ cnt P a := by
      intro P hP
      have hc : cnt P a ≠ 0 := by simpa using hP
      have hmem := (cnt_ne_zero_iff' P ha0).1 hc
      have hb : xval P ≠ b := fun h => ha P (Or.inl h) hmem
      have hβ : xval P ≠ β := fun h => ha P (Or.inr h) hmem
      rw [Units.val_zpow_eq_zpow_val, evU_inl_hB P hbβ hb hβ, divS_apply, PlacesK.ord_algebraMap P ha0,
        zpow_natCast]
    rw [Finset.prod_congr rfl hterm]
    obtain ⟨u, hu⟩ := norm_associated ha0
    obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have hev : ∀ c : K, (Algebra.norm K[X] a).eval c * r =
        ∏ P ∈ (finite_cnt ha0).toFinset, (c - xval P) ^ cnt P a := by
      intro c
      have h := congrArg (Polynomial.eval c) hu
      rw [eval_mul, ← hru, eval_C, eval_prod] at h
      rw [h]
      simp only [eval_pow, eval_sub, eval_X, eval_C]
    rw [show (Algebra.norm K[X] a).eval b / (Algebra.norm K[X] a).eval β =
        (Algebra.norm K[X] a).eval b * r / ((Algebra.norm K[X] a).eval β * r) from
      (mul_div_mul_right _ _ hr.ne_zero).symm, hev b, hev β, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    rw [← div_pow, ← neg_sub (xval P) b, ← neg_sub (xval P) β, neg_div_neg_eq]
  · intro P hP
    rw [Finsupp.mem_support_iff, divS_apply, PlacesK.ord_algebraMap P ha0] at hP
    simpa using hP

theorem weil_alg {a : Rfin K F} (ha0 : a ≠ 0) {b β : K} (hbβ : b ≠ β)
    (ha : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b ∨ xval P = β → a ∉ P.asIdeal) :
    evalD (algebraMap (Rfin K F) F a) ((PlacesK.div (hB F b β) : Divisor K F)) =
      evalD (hB F b β) ((PlacesK.div (algebraMap (Rfin K F) F a) : Divisor K F)) :=
  Units.ext ((lhs_alg ha).trans (rhs_alg ha0 hbβ ha).symm)

theorem res_poly (P : HeightOneSpectrum (Rfin K F)) (q : K[X]) :
    res K P (algebraMap K[X] (Rfin K F) q) = q.eval (xval P) := by
  refine res_unique ?_
  obtain ⟨r, hr⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := xval P)
  rw [IsScalarTower.algebraMap_apply K K[X] (Rfin K F), Polynomial.algebraMap_eq, ← map_sub, hr,
    map_mul]
  exact Ideal.mul_mem_right _ _ (xc_mem P)

theorem poly_notMem (P : HeightOneSpectrum (Rfin K F)) {q : K[X]} (h : q.eval (xval P) ≠ 0) :
    algebraMap K[X] (Rfin K F) q ∉ P.asIdeal := fun hm =>
  h (by rw [← res_poly]; exact res_unique (by rwa [map_zero, sub_zero]))

theorem placeVal_hB_eq_one {b β : K} (P : Place K F)
    (hP : ∀ P' : HeightOneSpectrum (Rfin K F), P = Sum.inl P' → xval P' ≠ b ∧ xval P' ≠ β) :
    placeVal P (hB F b β) = 1 := by
  rcases P with P | Q
  · obtain ⟨h1, h2⟩ := hP P rfl
    rw [hB, map_div₀, placeVal_inl, val_xsub_eq_one h1, val_xsub_eq_one h2, div_one]
  · rw [hB, map_div₀, val_inr_xs, val_inr_xs, div_self]
    exact (Valuation.ne_zero_iff _).2 (poly_ne_zero X_ne_zero)

theorem supp_hB {b β : K} {P : Place K F} (hP : P ∈ ((PlacesK.div (hB F b β) : Divisor K F)).support) :
    ∃ P' : HeightOneSpectrum (Rfin K F), P = Sum.inl P' ∧ (xval P' = b ∨ xval P' = β) := by
  by_contra hne
  push_neg at hne
  rw [Finsupp.mem_support_iff, PlacesK.div_apply, ord_eq_neg_log, placeVal_hB_eq_one P hne] at hP
  simp at hP

/-- **W6** (basic case of Weil reciprocity): `f ≠ 0` a unit at every finite place over `b` or `β`. -/
theorem weil_basic {f : F} (hf : f ≠ 0) {b β : K} (hbβ : b ≠ β)
    (hu : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b ∨ xval P = β → P.valuation F f = 1) :
    evalD f ((PlacesK.div (hB F b β) : Divisor K F)) = evalD (hB F b β) ((PlacesK.div f : Divisor K F)) := by
  classical
  obtain ⟨q, hq, hqb, a, ha⟩ := exists_poly_rep f {b, β} fun P hP => hu P (by simpa using hP)
  have hqF0 := poly_ne_zero (F := F) hq
  have hqF : algebraMap K[X] F q = algebraMap (Rfin K F) F (algebraMap K[X] (Rfin K F) q) :=
    IsScalarTower.algebraMap_apply _ _ _ _
  have hq0 : algebraMap K[X] (Rfin K F) q ≠ 0 := fun h => hqF0 (by rw [hqF, h, map_zero])
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact mul_ne_zero hqF0 hf ha.symm
  have hqP : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b ∨ xval P = β →
      algebraMap K[X] (Rfin K F) q ∉ P.asIdeal := by
    intro P hP
    refine poly_notMem P (hqb _ ?_)
    rcases hP with h | h <;> simp [h]
  have hqv : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b ∨ xval P = β →
      P.valuation F (algebraMap K[X] F q) = 1 := fun P hP => by
    rw [hqF]; exact val_eq_one_of_notMem P (hqP P hP)
  have haP : ∀ P : HeightOneSpectrum (Rfin K F), xval P = b ∨ xval P = β → a ∉ P.asIdeal := by
    intro P hP hm
    have h : P.valuation F (algebraMap (Rfin K F) F a) < 1 := (P.valuation_lt_one_iff_mem (K := F) a).2 hm
    rw [ha, map_mul, hqv P hP, hu P hP, mul_one] at h
    exact lt_irrefl _ h
  have L := evalD_mul (f := algebraMap K[X] F q) (g := f) ((PlacesK.div (hB F b β) : Divisor K F)) fun P hP => by
    obtain ⟨P', rfl, hP'⟩ := supp_hB hP
    exact ⟨hqv P' hP', hu P' hP'⟩
  rw [← ha, weil_alg ha0 hbβ haP, ha, PlacesK.div_mul hqF0 hf, evalD_add, hqF,
    weil_alg hq0 hbβ hqP] at L
  exact (mul_left_cancel L).symm

end BasB

end RamanujanPetersson.CupDuality

end

-- ===== S4.Def_RP_CupDuality_WeilSep =====
section

/-!
# Curve duality (unit S4-CurveDuality), Weil reciprocity parts W7 and W8: the general (disjoint) case

* `placeVal_placeEquiv`, `placeVal_hB_ne_one` (`(x-b)/(x-β)` is not a unit over `b` or `β`);
* `weil_gen`: Weil reciprocity for `f` and `(h+1)/h` in the `GenF K F h` package (`h` separating);
* `weil_sep`: Weil reciprocity when `g` has a simple pole somewhere (`h := (g-1)⁻¹` is then separating);
* `placeVal_eq_exp_neg_one`, `exists_simple_fib` (a finite place where `x - c` has a simple zero, `c` generic);
* **`weil_recip`**: for `f, g ≠ 0` with disjoint supports (`placeVal R g ≠ 1 → placeVal R f = 1`),
  `evalD f (div g) = evalD g (div f)` (in `Kˣ`, `K` algebraically closed).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Polynomial Module IsDedekindDomain IntermediateField

namespace RamanujanPetersson.CupDuality

open RamanujanPetersson.Places (Rfin Rinf Place Divisor cnt)
open RamanujanPetersson.PlacesK (divS divS_apply finite_cnt)
open RamanujanPetersson.JacComplete (placeVal placeVal_inl placeVal_inr ord_eq_neg_log placeEquiv divMap divMap_div
  GenF genEquiv genAlg_apply transcendental_of_ord_ne_zero finiteDimensional_adjoin_of_transcendental
  isSeparable_adjoin_of_val exists_fib_le_one_gen transcendental_xF)

section Sep

variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq (RatFunc K)]
variable {F : Type*} [Field F] [Algebra K F] [Algebra K[X] F] [Algebra (RatFunc K) F]
  [IsScalarTower K[X] (RatFunc K) F] [IsScalarTower K K[X] F] [FunctionField K F]
  [Algebra.IsSeparable (RatFunc K) F]

theorem placeVal_placeEquiv {F' : Type*} [Field F'] [Algebra K F'] [Algebra K[X] F'] [Algebra (RatFunc K) F']
    [IsScalarTower K[X] (RatFunc K) F'] [IsScalarTower K K[X] F'] [FunctionField K F']
    [Algebra.IsSeparable (RatFunc K) F'] (σ : F ≃ₐ[K] F') (P : Place K F) (f : F) :
    placeVal (placeEquiv σ P) (σ f) = placeVal P f := by
  simpa using placeVal_placeEquiv_sub σ P f 0

/-- `(x-b)/(x-β)` is not a unit at a finite place over `b` or `β`. -/
theorem placeVal_hB_ne_one {b β : K} (hbβ : b ≠ β) (P : HeightOneSpectrum (Rfin K F))
    (hP : xval P = b ∨ xval P = β) : placeVal (Sum.inl P : Place K F) (hB F b β) ≠ 1 := by
  rw [hB, map_div₀, placeVal_inl]
  rcases hP with h | h
  · subst h
    rw [val_xsub_eq_one hbβ, div_one, xs_eq_rfin]
    exact ne_of_lt ((P.valuation_lt_one_iff_mem _).2 (xc_mem P))
  · subst h
    rw [val_xsub_eq_one (Ne.symm hbβ), one_div, inv_ne_one, xs_eq_rfin]
    exact ne_of_lt ((P.valuation_lt_one_iff_mem _).2 (xc_mem P))

section Gen

variable (h : F) [Fact (Transcendental K h)] [FiniteDimensional K⟮h⟯ F] [Algebra.IsSeparable K⟮h⟯ F]

/-- **W7, coordinate form**: Weil reciprocity for `f` and `(h+1)/h` when `h` is separating. -/
theorem weil_gen {f : F} (hf : f ≠ 0)
    (hdis : ∀ R : Place K F, placeVal R ((h + 1) / h) ≠ 1 → placeVal R f = 1) :
    evalD f (PlacesK.div ((h + 1) / h) : Divisor K F) = evalD ((h + 1) / h) (PlacesK.div f : Divisor K F) := by
  have key : genEquiv K F h ((h + 1) / h) = hB (GenF K F h) (-1 : K) 0 := by
    rw [hB, genAlg_apply, genAlg_apply, ← map_div₀]
    congr 1
    simp only [map_add, aeval_X, map_neg, map_one, map_zero, sub_zero, sub_neg_eq_add]
  have hσf : genEquiv K F h f ≠ 0 := fun e => hf ((genEquiv K F h).injective (by rw [e, map_zero]))
  have hu : ∀ P' : HeightOneSpectrum (Rfin K (GenF K F h)), xval P' = (-1 : K) ∨ xval P' = 0 →
      P'.valuation (GenF K F h) (genEquiv K F h f) = 1 := by
    intro P' hP'
    have hne := placeVal_hB_ne_one (F := GenF K F h) (show (-1 : K) ≠ 0 by norm_num) P' hP'
    obtain ⟨R, hR⟩ := (placeEquiv (genEquiv K F h)).surjective (Sum.inl P')
    rw [← key, ← hR, placeVal_placeEquiv] at hne
    have e := placeVal_placeEquiv (genEquiv K F h) R f
    rw [hR, placeVal_inl] at e
    rw [e]
    exact hdis R hne
  have e := weil_basic (F := GenF K F h) hσf (show (-1 : K) ≠ 0 by norm_num) hu
  rw [← key, ← divMap_div (genEquiv K F h) ((h + 1) / h), ← divMap_div (genEquiv K F h) f,
    evalD_divMap, evalD_divMap] at e
  exact e

end Gen

/-- **W7**: Weil reciprocity when `g` has a simple pole at some place (`f` a unit wherever `g` is not). -/
theorem weil_sep {f g : F} (hf : f ≠ 0) {P : Place K F} (hP : placeVal P g = WithZero.exp (1 : ℤ))
    (hdis : ∀ R : Place K F, placeVal R g ≠ 1 → placeVal R f = 1) :
    evalD f (PlacesK.div g : Divisor K F) = evalD g (PlacesK.div f : Divisor K F) := by
  have hlt : placeVal P (1 : F) < placeVal P g := by
    rw [map_one, hP, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hg1 : placeVal P (g - 1) = WithZero.exp (1 : ℤ) := by
    rw [(placeVal P).map_sub_eq_of_lt_left hlt, hP]
  have hgne : g - 1 ≠ 0 := fun e => by
    rw [e, map_zero] at hg1
    exact WithZero.exp_ne_zero hg1.symm
  obtain ⟨h, hh_def⟩ : ∃ h : F, h = (g - 1)⁻¹ := ⟨_, rfl⟩
  have hval : placeVal P h = WithZero.exp (-1 : ℤ) := by rw [hh_def, map_inv₀, hg1, WithZero.exp_neg]
  have hord : P.ord h ≠ 0 := by rw [ord_eq_neg_log, hval, WithZero.log_exp]; norm_num
  have hh := transcendental_of_ord_ne_zero hord
  have : Fact (Transcendental K h) := ⟨hh⟩
  have : FiniteDimensional K⟮h⟯ F := finiteDimensional_adjoin_of_transcendental (x := algebraMap K[X] F X) hh
  have : Algebra.IsSeparable K⟮h⟯ F :=
    isSeparable_adjoin_of_val (x := algebraMap K[X] F X) hh (placeVal P) hval
  have hg : (h + 1) / h = g := by
    rw [hh_def, div_eq_mul_inv, inv_inv, add_mul, inv_mul_cancel₀ hgne]
    ring
  rw [← hg] at hdis ⊢
  exact weil_gen h hf hdis

theorem placeVal_eq_exp_neg_one {R : Place K F} {y : F} (hy : y ≠ 0) (h1 : placeVal R y < 1)
    (h2 : R.ord y ≤ 1) : placeVal R y = WithZero.exp (-1 : ℤ) := by
  have hne : placeVal R y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  rw [ord_eq_neg_log] at h2
  rw [← WithZero.exp_log hne] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  congr 1
  omega

/-- For all but finitely many `c`, some finite place over `c` is a simple zero of `x - c`. -/
theorem exists_simple_fib : ∃ B0 : Finset K, ∀ c ∉ B0, ∃ Q : HeightOneSpectrum (Rfin K F),
    xval Q = c ∧ placeVal (Sum.inl Q : Place K F) (algebraMap K[X] F (X - C c)) = WithZero.exp (-1 : ℤ) := by
  have : Fact (Transcendental K (algebraMap K[X] F X)) := ⟨transcendental_xF K F⟩
  obtain ⟨B0, hB0⟩ := exists_fib_le_one_gen (K := K) (algebraMap K[X] F X)
  refine ⟨B0, fun c hc => ?_⟩
  have hpos : 0 < finrank K[X] (Rfin K F) := Module.finrank_pos
  have hs := sum_cnt_fib (F := F) c
  obtain ⟨Q, hQ⟩ : (finite_cnt (xc_ne_zero F c)).toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e
    rw [e, Finset.sum_empty] at hs
    omega
  have hcnt : cnt Q (algebraMap K[X] (Rfin K F) (X - C c)) ≠ 0 := by simpa using hQ
  have hmem := (cnt_ne_zero_iff' Q (xc_ne_zero F c)).1 hcnt
  have hxQ : xval Q = c := by
    by_contra hne
    exact xsub_notMem hne hmem
  refine ⟨Q, hxQ, placeVal_eq_exp_neg_one (poly_ne_zero (X_sub_C_ne_zero c)) ?_ ?_⟩
  · rw [placeVal_inl, xs_eq_rfin]
    exact (Q.valuation_lt_one_iff_mem _).2 hmem
  · rw [xs_eq]
    exact hB0 c hc (Sum.inl Q)

/-- **W8 (Weil reciprocity, disjoint supports)**: for `f, g ≠ 0` such that `f` is a unit wherever `g` is not,
`evalD f (div g) = evalD g (div f)` in `Kˣ`. -/
theorem weil_recip {f g : F} (hf : f ≠ 0) (hg : g ≠ 0)
    (hdis : ∀ R : Place K F, placeVal R g ≠ 1 → placeVal R f = 1) :
    evalD f (PlacesK.div g : Divisor K F) = evalD g (PlacesK.div f : Divisor K F) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset K, T = (((PlacesK.div f : Divisor K F).support ∪
      (PlacesK.div g : Divisor K F).support).image fun R => Sum.elim (fun P => xval P) (fun _ => (0 : K)) R) :=
    ⟨_, rfl⟩
  obtain ⟨B0, hB0⟩ := exists_simple_fib (K := K) (F := F)
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (T ∪ B0)
  obtain ⟨c', hc'⟩ := Infinite.exists_notMem_finset (insert c T)
  have hcT : c ∉ T := fun h => hc (Finset.mem_union_left _ h)
  have hcB : c ∉ B0 := fun h => hc (Finset.mem_union_right _ h)
  have hc'T : c' ∉ T := fun h => hc' (Finset.mem_insert_of_mem h)
  have hc'c : c' ≠ c := fun h => hc' (h ▸ Finset.mem_insert_self _ _)
  obtain ⟨Q, hQc, hQv⟩ := hB0 c hcB
  have hsupp : ∀ {y : F}, y ≠ 0 → ∀ R : Place K F, placeVal R y ≠ 1 →
      R ∈ (PlacesK.div y : Divisor K F).support := fun hy R hR =>
    Finsupp.mem_support_iff.2 fun h0 => hR (placeVal_eq_one_of_ord R hy (by rwa [PlacesK.div_apply] at h0))
  have hsupp' : ∀ {y : F} (R : Place K F), R ∈ (PlacesK.div y : Divisor K F).support → placeVal R y ≠ 1 :=
    fun R hR h1 => Finsupp.mem_support_iff.1 hR (by rw [PlacesK.div_apply, ord_eq_neg_log, h1]; simp)
  have hxvT : ∀ P' : HeightOneSpectrum (Rfin K F), (Sum.inl P' : Place K F) ∈
      (PlacesK.div f : Divisor K F).support ∪ (PlacesK.div g : Divisor K F).support → xval P' ∈ T := by
    intro P' hP'
    rw [hT]
    exact Finset.mem_image.2 ⟨Sum.inl P', hP', rfl⟩
  obtain ⟨u, hu_def⟩ : ∃ u : F, u = hB F c' c := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by
    rw [hu_def, hB]
    exact div_ne_zero (poly_ne_zero (X_sub_C_ne_zero c')) (poly_ne_zero (X_sub_C_ne_zero c))
  have hu1 : ∀ R ∈ (PlacesK.div f : Divisor K F).support ∪ (PlacesK.div g : Divisor K F).support,
      placeVal R u = 1 := by
    intro R hR
    rw [hu_def]
    refine placeVal_hB_eq_one R fun P' hP' => ?_
    subst hP'
    have hm := hxvT P' hR
    exact ⟨fun e => hc'T (e ▸ hm), fun e => hcT (e ▸ hm)⟩
  have hfg : ∀ R : Place K F, placeVal R f ≠ 1 → placeVal R g = 1 := fun R hR => by
    by_contra hg'
    exact hR (hdis R hg')
  have hgQ : placeVal (Sum.inl Q : Place K F) g = 1 := by
    by_contra hne
    exact hcT (hQc ▸ hxvT Q (Finset.mem_union_right _ (hsupp hg _ hne)))
  have hQc' : xval Q ≠ c' := by rw [hQc]; exact hc'c.symm
  have huQ : placeVal (Sum.inl Q : Place K F) u = WithZero.exp (1 : ℤ) := by
    rw [hu_def, hB, map_div₀, hQv, placeVal_inl, val_xsub_eq_one hQc', one_div, ← WithZero.exp_neg, neg_neg]
  have hguQ : placeVal (Sum.inl Q : Place K F) (g * u) = WithZero.exp (1 : ℤ) := by
    rw [map_mul, hgQ, huQ, one_mul]
  have hdis' : ∀ R : Place K F, placeVal R (g * u) ≠ 1 → placeVal R f = 1 := fun R hR => by
    by_contra hRf
    have hm := Finset.mem_union_left (PlacesK.div g : Divisor K F).support (hsupp hf R hRf)
    exact hR (by rw [map_mul, hfg R hRf, hu1 R hm, one_mul])
  have e1 := weil_sep hf hguQ hdis'
  have e2 : evalD f (PlacesK.div u : Divisor K F) = evalD u (PlacesK.div f : Divisor K F) := by
    rw [hu_def]
    refine weil_basic hf hc'c fun P' hP' => ?_
    by_contra hne
    have hm := hxvT P' (Finset.mem_union_left _ (hsupp hf _ (by rwa [placeVal_inl])))
    rcases hP' with e | e
    · exact hc'T (e ▸ hm)
    · exact hcT (e ▸ hm)
  rw [PlacesK.div_mul hg hu0, evalD_add, evalD_mul _ fun R hR =>
    ⟨hfg R (hsupp' R hR), hu1 R (Finset.mem_union_left _ hR)⟩, e2] at e1
  exact mul_right_cancel e1

end Sep

end RamanujanPetersson.CupDuality

end


