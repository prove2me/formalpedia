-- Prove2me | Definitions.hex_3c.hex_46.Def_HodgeComputerFPT_FermatPcurv
-- name    : HodgeComputerFPT_FermatPcurv
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:01:03.192328+00:00
-- url     : https://prove2.me/theorems/3c46e52c-43c7-5a6c-86fa-6abaaae753dc
-- title:
--   Fermat two-prime `p`-curvature and symbol detector
-- statement:
--   For any field `K` with `NeZero (6 : K)`:
--   - Builds the explicit Fermat symbol detector `normalForm K u : Symbols K (fermatH K) →ₗ[K] K`
--   dual to the 48 normalized basis symbols `basisSymbol (fermatH K)`, proving their
--   linear independence over `K` (both in char 0 and char `p > 6`).
--   - Computes the exact prime-iterate entry `pcurvEntry p m u s : ZMod p` for every
--   `m : Fin 36` and proves complementary support:
--   - At split primes `p > 6`, `p ≡ 1 [MOD 6]`: strictly forward `B6 → B12` on `exponentEdge`.
--   - At inert primes `q > 6`, `q ≡ 5 [MOD 6]`: strictly reverse `B12 → B6` on `exponentEdge`.
--   - Wires these blocks directly into `FptStrictGrowth.nonsplit_dichotomy` to prove
--   `opposite_prime_dichotomy`.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/data/four-plus-two-residual/FptFermatPcurv.lean

import Definitions.hex_e2.hex_f3.Def_HodgeComputerFPT_Monomials
import Definitions.hex_14.hex_5e.Def_HodgeComputerFPT_StrictGrowth
import Definitions.hex_a9.hex_a6.Def_HodgeComputerFPT_Symbols
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Fermat two-prime `p`-curvature and symbol detector

For any field `K` with `NeZero (6 : K)`:
- Builds the explicit Fermat symbol detector `normalForm K u : Symbols K (fermatH K) →ₗ[K] K`
  dual to the 48 normalized basis symbols `basisSymbol (fermatH K)`, proving their
  linear independence over `K` (both in char 0 and char `p > 6`).
- Computes the exact prime-iterate entry `pcurvEntry p m u s : ZMod p` for every
  `m : Fin 36` and proves complementary support:
  - At split primes `p > 6`, `p ≡ 1 [MOD 6]`: strictly forward `B6 → B12` on `exponentEdge`.
  - At inert primes `q > 6`, `q ≡ 5 [MOD 6]`: strictly reverse `B12 → B6` on `exponentEdge`.
- Wires these blocks directly into `FptStrictGrowth.nonsplit_dichotomy` to prove
  `opposite_prime_dichotomy`.
-/

set_option autoImplicit false
noncomputable section

namespace FptFermatPcurv

open MvPolynomial FptMonomials FptSymbols FptStrictGrowth
open scoped BigOperators

section StripArithmetic

/-- Integer numerator product accumulated while reducing one Fermat coordinate. -/
def rowFactor (p q b : ℕ) : ZMod p :=
  if b + 1 = 6 then 0 else
    ∏ j ∈ Finset.range q, ((b + 1 + 6 * j : ℕ) : ZMod p)

private theorem strip {p a m q b : ℕ} (hp : 6 < p) (ha : a + 1 < 6)
    (hb : b < 6) (he : a + p * m = 6 * q + b) :
    (b + 1 ≠ 6 ∧ ∀ j < q, ¬ p ∣ b + 1 + 6 * j) ↔
    ∀ h ≤ m, ¬ 6 ∣ a + 1 + p * h := by
  constructor
  · rintro ⟨hend, hstrip⟩ h hm ⟨t, ht⟩
    by_cases eq : h = m
    · subst h
      have hbd : 6 ∣ b + 1 := by
        apply (Nat.dvd_add_iff_right (dvd_mul_right 6 q)).mpr
        exact ⟨t, by omega⟩
      exact hend (by have := Nat.le_of_dvd (by omega) hbd; omega)
    · have hmul := Nat.mul_le_mul_left p (show h + 1 ≤ m by omega)
      rw [Nat.mul_succ] at hmul
      have htq : t ≤ q := by
        apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 6)
        omega
      have htpos : 0 < t := by
        by_contra! hz
        simp [show t = 0 by omega] at ht
      apply hstrip (q - t) (by omega)
      refine ⟨m - h, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub]
      omega
  · intro nohit
    constructor
    · intro eq
      exact nohit m le_rfl ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
    · rintro j hj ⟨k, hk⟩
      have hmul := Nat.mul_le_mul_left 6 (show j + 1 ≤ q by omega)
      rw [Nat.mul_succ] at hmul
      have hkpos : 0 < k := by
        by_contra! hz
        simp [show k = 0 by omega] at hk
      have hkm : k ≤ m := by
        by_contra! hm
        have hh := Nat.mul_le_mul_left p (show m + 1 ≤ k by omega)
        rw [Nat.mul_succ] at hh
        omega
      apply nohit (m - k) (Nat.sub_le _ _)
      refine ⟨q - j, ?_⟩
      rw [Nat.mul_sub, Nat.mul_sub]
      omega

theorem rowFactor_ne_zero_iff {p a m q b : ℕ} [Fact p.Prime] (hp : 6 < p)
    (ha : a + 1 < 6) (hb : b < 6) (he : a + p * m = 6 * q + b) :
    rowFactor p q b ≠ 0 ↔ ∀ h ≤ m, ¬ 6 ∣ a + 1 + p * h := by
  rw [← strip hp ha hb he]
  by_cases hd : b + 1 = 6
  · simp [rowFactor, hd]
  · simp only [rowFactor, if_neg hd, Finset.prod_ne_zero_iff, Finset.mem_range,
      and_iff_right hd]
    apply forall_congr'
    intro j
    exact forall_congr' fun _ => not_congr (ZMod.natCast_eq_zero_iff _ _)

theorem rowFactor_split {p a m q b : ℕ} [Fact p.Prime] (hp : 6 < p)
    (ha : a + 1 < 6) (hb : b < 6) (he : a + p * m = 6 * q + b)
    (hpd : p ≡ 1 [MOD 6]) :
    rowFactor p q b ≠ 0 ↔ a + m + 1 < 6 := by
  rw [rowFactor_ne_zero_iff hp ha hb he]
  have corr (h : ℕ) : 6 ∣ a + 1 + p * h ↔ 6 ∣ a + 1 + h := by
    simpa only [one_mul] using ((hpd.mul_right h).add_left (a + 1)).dvd_iff (dvd_refl 6)
  constructor
  · intro hh
    by_contra! hx
    apply hh (6 - (a + 1)) (by omega)
    exact (corr _).mpr (by rw [show a + 1 + (6 - (a + 1)) = 6 by omega])
  · intro hs h hm hh
    have := Nat.le_of_dvd (by omega) ((corr h).mp hh)
    omega

theorem rowFactor_inert {p a m q b : ℕ} [Fact p.Prime] (hp : 6 < p)
    (ha : a + 1 < 6) (hb : b < 6) (he : a + p * m = 6 * q + b)
    (hpd : 6 ∣ p + 1) :
    rowFactor p q b ≠ 0 ↔ m ≤ a := by
  rw [rowFactor_ne_zero_iff hp ha hb he]
  constructor
  · intro hh
    by_contra! hx
    apply hh (a + 1) (by omega)
    simpa only [Nat.add_mul, one_mul, Nat.add_comm (a + 1)] using dvd_mul_of_dvd_left hpd (a + 1)
  · intro hs h hm hh
    have hx : a + 1 + p * h = (a + 1 - h) + (p + 1) * h := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [hx] at hh
    have hd := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hpd h)).mpr hh
    have := Nat.le_of_dvd (by omega) hd
    omega

def count (p : ℕ) (a e : Tuple) (k : Fin 4) : ℕ := (a k + p * e k) / 6
def terminal (p : ℕ) (a e : Tuple) (k : Fin 4) : ℕ := (a k + p * e k) % 6

private theorem division (p : ℕ) (a e : Tuple) (k : Fin 4) :
    a k + p * e k = 6 * count p a e k + terminal p a e k :=
  (Nat.div_add_mod _ _).symm

private theorem tail_lt (p : ℕ) (a e : Tuple) (k : Fin 4) : terminal p a e k < 6 :=
  Nat.mod_lt _ (by decide)

/-- The 4-coordinate reduced residue entry in `ZMod p`. -/
def reducedEntry (p : ℕ) [Fact p.Prime] (a e out : Tuple) : ZMod p :=
  if terminal p a e = out then
    ∏ k : Fin 4, rowFactor p (count p a e k) (terminal p a e k) /
      (6 : ZMod p) ^ (count p a e k)
  else 0

private theorem six_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : 6 < p) : (6 : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff 6 p).mp h
  have := Nat.le_of_dvd (by decide) hd
  omega

private theorem reducedEntry_ne_zero_iff {p : ℕ} [Fact p.Prime] (hp : 6 < p)
    (a e out : Tuple) :
    reducedEntry p a e out ≠ 0 ↔
      terminal p a e = out ∧ ∀ k : Fin 4, rowFactor p (count p a e k) (terminal p a e k) ≠ 0 := by
  have h6 : (6 : ZMod p) ≠ 0 := six_ne_zero_zmod hp
  by_cases h : terminal p a e = out
  · simp [reducedEntry, h, Finset.prod_ne_zero_iff, h6]
  · simp [reducedEntry, h]

theorem reducedEntry_split {p : ℕ} [Fact p.Prime] (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (a e out : Tuple) (ha : ∀ k, a k ≤ 4) (ho : ∀ k, out k ≤ 4) :
    reducedEntry p a e out ≠ 0 ↔ ∀ k, a k + e k = out k := by
  rw [reducedEntry_ne_zero_iff hp]
  have hr (k : Fin 4) := rowFactor_split hp (show a k + 1 < 6 by have := ha k; omega)
    (tail_lt p a e k) (division p a e k) hs
  have term (k : Fin 4) (h : a k + e k + 1 < 6) : terminal p a e k = a k + e k := by
    have he := ((hs.mul_right (e k)).add_left (a k))
    change (a k + p * e k) % 6 = (a k + 1 * e k) % 6 at he
    simpa only [terminal, one_mul, Nat.mod_eq_of_lt (show a k + e k < 6 by omega)] using he
  constructor
  · rintro ⟨h, hv⟩ k
    exact (term k ((hr k).mp (hv k))).symm.trans (congrFun h k)
  · intro he
    have h (k : Fin 4) : a k + e k + 1 < 6 := by
      rw [he k]; have := ho k; omega
    exact ⟨funext fun k => (term k (h k)).trans (he k), fun k => (hr k).mpr (h k)⟩

theorem reducedEntry_inert {p : ℕ} [Fact p.Prime] (hp : 6 < p) (hi : p ≡ 5 [MOD 6])
    (a e out : Tuple) (ha : ∀ k, a k ≤ 4) :
    reducedEntry p a e out ≠ 0 ↔ ∀ k, out k + e k = a k := by
  rw [reducedEntry_ne_zero_iff hp]
  have hdvd : 6 ∣ p + 1 := by
    have h1 : p % 6 = 5 := hi
    omega
  have hr (k : Fin 4) := rowFactor_inert hp (show a k + 1 < 6 by have := ha k; omega)
    (tail_lt p a e k) (division p a e k) hdvd
  have term (k : Fin 4) (h : e k ≤ a k) : terminal p a e k = a k - e k := by
    have h6 : a k + p * e k = (a k - e k) + (p + 1) * e k := by
      rw [Nat.add_mul, one_mul]
      omega
    obtain ⟨t, ht⟩ := hdvd
    rw [terminal, h6, ht, mul_assoc, Nat.add_mul_mod_self_left]
    have hak := ha k
    exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨h, hv⟩ k
    have hle : e k ≤ a k := (hr k).mp (hv k)
    have htk : terminal p a e k = out k := congrFun h k
    rw [term k hle] at htk
    omega
  · intro he
    have hle (k : Fin 4) : e k ≤ a k := by have := he k; omega
    refine ⟨funext fun k => ?_, fun k => (hr k).mpr (hle k)⟩
    rw [term k (hle k)]
    have := he k
    omega

/-- Exact normalized Fermat `p`-curvature matrix entry in `ZMod p` for direction `E36 m`. -/
def pcurvEntry (p : ℕ) [Fact p.Prime] (m : Fin 36) (u s : Label) : ZMod p :=
  (-1 : ZMod p) ^ p * reducedEntry p (labelTuple s) (E36 m) (labelTuple u)

theorem pcurvEntry_ne_zero_iff {p : ℕ} [Fact p.Prime] (m : Fin 36) (u s : Label) :
    pcurvEntry p m u s ≠ 0 ↔ reducedEntry p (labelTuple s) (E36 m) (labelTuple u) ≠ 0 := by
  simp [pcurvEntry]

/-- At any split prime `p > 6`, `p ≡ 1 [MOD 6]`, the `p`-curvature matrix is supported
strictly on the forward `B6 → B12` block matching `exponentEdge`. -/
theorem pcurvEntry_split_support {p : ℕ} [Fact p.Prime] (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (m : Fin 36) (u s : Label) :
    pcurvEntry p m u s ≠ 0 ↔
      match s, u with
      | .inl i, .inr j => exponentEdge m i j
      | _, _ => False := by
  rw [pcurvEntry_ne_zero_iff,
    reducedEntry_split hp hs _ _ _ (labelTuple_le_four s) (labelTuple_le_four u)]
  rcases s with i | j <;> rcases u with i' | j'
  · refine ⟨fun h => ?_, False.elim⟩
    have h1 := B6_deg i
    have h2 := B6_deg i'
    have h3 := E36_deg m
    have h0 := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
    unfold totalDeg at h1 h2 h3
    simp only [labelTuple] at h0 h1' h2' h3'
    omega
  · rfl
  · refine ⟨fun h => ?_, False.elim⟩
    have h1 := B12_deg j
    have h2 := B6_deg i'
    have h3 := E36_deg m
    have h0 := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
    unfold totalDeg at h1 h2 h3
    simp only [labelTuple] at h0 h1' h2' h3'
    omega
  · refine ⟨fun h => ?_, False.elim⟩
    have h1 := B12_deg j
    have h2 := B12_deg j'
    have h3 := E36_deg m
    have h0 := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
    unfold totalDeg at h1 h2 h3
    simp only [labelTuple] at h0 h1' h2' h3'
    omega

/-- At any inert prime `q > 6`, `q ≡ 5 [MOD 6]`, the `q`-curvature matrix is supported
strictly on the reverse `B12 → B6` block matching `exponentEdge`. -/
theorem pcurvEntry_inert_support {q : ℕ} [Fact q.Prime] (hq : 6 < q) (hi : q ≡ 5 [MOD 6])
    (m : Fin 36) (u s : Label) :
    pcurvEntry q m u s ≠ 0 ↔
      match s, u with
      | .inr j, .inl i => exponentEdge m i j
      | _, _ => False := by
  rw [pcurvEntry_ne_zero_iff,
    reducedEntry_inert hq hi _ _ _ (labelTuple_le_four s)]
  rcases s with i | j <;> rcases u with i' | j'
  · refine ⟨fun h => ?_, False.elim⟩
    have h1 := B6_deg i
    have h2 := B6_deg i'
    have h3 := E36_deg m
    have h0 := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
    unfold totalDeg at h1 h2 h3
    simp only [labelTuple] at h0 h1' h2' h3'
    omega
  · refine ⟨fun h => ?_, False.elim⟩
    have h1 := B6_deg i
    have h2 := B12_deg j'
    have h3 := E36_deg m
    have h0 := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
    unfold totalDeg at h1 h2 h3
    simp only [labelTuple] at h0 h1' h2' h3'
    omega
  · rfl
  · refine ⟨fun h => ?_, False.elim⟩
    have h1 := B12_deg j
    have h2 := B12_deg j'
    have h3 := E36_deg m
    have h0 := h 0; have h1' := h 1; have h2' := h 2; have h3' := h 3
    unfold totalDeg at h1 h2 h3
    simp only [labelTuple] at h0 h1' h2' h3'
    omega

end StripArithmetic

section FermatDetector

variable (K : Type*) [Field K]

private theorem partial_fermatH (i : Fin 4) :
    pderiv i (fermatH K) = C (6 : K) * X i ^ 5 := by
  rw [map_ofNat]
  fin_cases i <;>
    simp [fermatH, map_add, Derivation.leibniz_pow]

private def coordCoeff (b n : ℕ) : K :=
  if n % 6 = b then ∏ j ∈ Finset.range (n / 6), (((b + 1 + 6 * j : ℕ) : K) / 6) else 0

private theorem coordCoeff_step (b n : ℕ) :
    coordCoeff K b (n + 6) = coordCoeff K b n * ((n + 1 : ℕ) : K) / 6 := by
  unfold coordCoeff
  rw [Nat.add_mod_right, Nat.add_div_right _ (by decide : 0 < 6)]
  by_cases h : n % 6 = b
  · rw [if_pos h, if_pos h, Finset.prod_range_succ]
    have he : b + 1 + 6 * (n / 6) = n + 1 := by
      have := Nat.mod_add_div n 6; omega
    rw [he, mul_div_assoc]
  · simp [h]

private def component (u : Label) (a : Exp) (i : Fin 4) : K :=
  coordCoeff K (labelTuple u i) (a i)

private def weight (u : Label) (a : Exp) : K :=
  ∏ i : Fin 4, component K u a i

variable [NeZero (6 : K)]

private theorem weight_axis (u : Label) (i : Fin 4) (a : Exp) :
    (6 : K) * weight K u (a + Finsupp.single i 5) =
      (a i : K) * weight K u (a - Finsupp.single i 1) := by
  classical
  let R := ∏ k ∈ (Finset.univ : Finset (Fin 4)).erase i, component K u a k
  have same (v : Exp) (h : ∀ j, j ≠ i → v j = a j) :
      weight K u v = component K u v i * R := by
    rw [weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    exact Finset.prod_congr rfl fun j hj => congrArg _ (h j (Finset.mem_erase.mp hj).1)
  rw [same _ (fun j hj => by simp [hj.symm]), same _ (fun j hj => by simp [hj.symm])]
  dsimp only [component]
  simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
  have h6 : (6 : K) ≠ 0 := NeZero.ne (6 : K)
  by_cases hz : a i = 0
  · have hne : (5 : ℕ) ≠ labelTuple u i := by
      have := labelTuple_le_four u i; omega
    simp [hz, coordCoeff, hne]
  · have he : a i + 5 = (a i - 1) + 6 := by omega
    rw [he, coordCoeff_step K, show a i - 1 + 1 = a i by omega]
    field_simp [h6]

private def onPolynomial (u : Label) : MvPolynomial (Fin 4) K →ₗ[K] K :=
  (basisMonomials (Fin 4) K).constr K (weight K u)

omit [NeZero (6 : K)] in
private theorem onPolynomial_monomial (u : Label) (a : Exp) (c : K) :
    onPolynomial K u (monomial a c) = c * weight K u a := by
  have e : monomial a c = c • basisMonomials (Fin 4) K a := by
    rw [coe_basisMonomials, smul_monomial]; simp
  rw [e, map_smul]
  exact congrArg (c * ·) ((basisMonomials (Fin 4) K).constr_basis K (weight K u) a)

private theorem onPolynomial_divergence (u : Label) (i : Fin 4) (Q : MvPolynomial (Fin 4) K) :
    onPolynomial K u (Q * pderiv i (fermatH K)) = onPolynomial K u (pderiv i Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [partial_fermatH, X_pow_eq_monomial, C_mul_monomial, monomial_mul,
      pderiv_monomial, onPolynomial_monomial, onPolynomial_monomial, mul_one]
    change c * (6 : K) * weight K u (a + Finsupp.single i 5) =
      c * (a i : K) * weight K u (a - Finsupp.single i 1)
    rw [mul_assoc, mul_assoc, weight_axis]
  | add P Q hP hQ => simp only [add_mul, map_add, hP, hQ]

/-- Exact Fermat symbol detector `Symbols K (fermatH K) →ₗ[K] K` dual to the 48 basis symbols. -/
def normalForm (u : Label) : Symbols K (fermatH K) →ₗ[K] K :=
  let L : Poles K →ₗ[K] K := Finsupp.lsum K (fun _ => onPolynomial K u)
  (relations K (fermatH K)).liftQ L (Submodule.span_le.mpr (by
    rintro _ ⟨k, i, Q, rfl⟩
    change L (relGen K (fermatH K) k i Q) = 0
    simp only [L, relGen, map_sub, Finsupp.lsum_single, onPolynomial_divergence, sub_self]))

@[simp] theorem normalForm_symbol (u : Label) (k : ℕ) (P : MvPolynomial (Fin 4) K) :
    normalForm K u (symbol K (fermatH K) k P) = onPolynomial K u P := by
  change Finsupp.lsum K (fun _ : ℕ => onPolynomial K u) (Finsupp.single k P) = _
  exact Finsupp.lsum_single _ _ _ _

theorem normalForm_monomial (u : Label) (k : ℕ) (a : Exp) (c : K) :
    normalForm K u (symbol K (fermatH K) k (monomial a c)) =
      c * ∏ i : Fin 4,
        (if a i % 6 = labelTuple u i then
          ∏ j ∈ Finset.range (a i / 6), (((labelTuple u i + 1 + 6 * j : ℕ) : K) / 6)
        else 0) :=
  (normalForm_symbol K u k _).trans (onPolynomial_monomial K u a c)

theorem normalForm_basisSymbol (u s : Label) :
    normalForm K u (basisSymbol (fermatH K) s) = if s = u then 1 else 0 := by
  classical
  rw [basisSymbol, mon, normalForm_symbol, onPolynomial_monomial, one_mul, weight]
  have entry (i : Fin 4) : component K u (toExp (labelTuple s)) i =
      if labelTuple s i = labelTuple u i then 1 else 0 := by
    have hlt : labelTuple s i < 6 := by have := labelTuple_le_four s i; omega
    simp [component, coordCoeff, Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  simp only [entry]
  split_ifs with h
  · subst s; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp fun e => h (labelTuple_injective e)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The 48 Fermat basis symbols are linearly independent over any field `K` with `6 ≠ 0`. -/
theorem fermat_basisSymbol_linearIndependent :
    LinearIndependent K (basisSymbol (fermatH K)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  have he := congrArg (normalForm K u) hc
  simp only [map_sum, map_smul, normalForm_basisSymbol, map_zero, smul_eq_mul,
    mul_ite, mul_one, mul_zero] at he
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using he

/-- Evaluating `normalForm K u` on the `p`-fold Fermat iterate yields `ι (pcurvEntry p m u s)`. -/
theorem normalForm_pcurv_monomial {p : ℕ} [Fact p.Prime] [NeZero (6 : ZMod p)]
    (ι : ZMod p →+* K) (m : Fin 36) (u s : Label) (k : ℕ) :
    normalForm K u ((-1 : K) ^ p •
      symbol K (fermatH K) k (mon K (fun i => labelTuple s i + p * E36 m i))) =
      ι (pcurvEntry p m u s) := by
  classical
  rw [map_smul, smul_eq_mul, mon, normalForm_monomial, one_mul]
  simp only [pcurvEntry, map_mul, map_pow, map_neg, map_one]
  congr 1
  unfold reducedEntry
  by_cases h : terminal p (labelTuple s) (E36 m) = labelTuple u
  · rw [if_pos h, map_prod]
    apply Finset.prod_congr rfl
    intro i _
    have hi : (labelTuple s i + p * E36 m i) % 6 = labelTuple u i := congrFun h i
    have hu : labelTuple u i + 1 ≠ 6 := by have := labelTuple_le_four u i; omega
    simp only [toExp_apply, hi, ite_true, rowFactor, count, terminal, if_neg hu,
      map_div₀, map_prod, map_pow, map_natCast, map_ofNat, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_range]
  · rw [if_neg h, map_zero]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [toExp_apply]; exact if_neg hi)

end FermatDetector

section OppositePrimeDichotomy

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]

/-- The `48 × 48` normalized Fermat `p`-curvature matrix over `K` in direction `E36 m`. -/
def pcurvMatrix (ι : ZMod p →+* K) (m : Fin 36) : Matrix Label Label K :=
  fun u s => ι (pcurvEntry p m u s)

def splitBlock (ι : ZMod p →+* K) (m : Fin 36) : Matrix (Fin 16) (Fin 32) K :=
  fun j i => pcurvMatrix ι m (.inr j) (.inl i)

def inertBlock (ι : ZMod p →+* K) (m : Fin 36) : Matrix (Fin 32) (Fin 16) K :=
  fun i j => pcurvMatrix ι m (.inl i) (.inr j)

theorem split_action (ι : ZMod p →+* K) (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (m : Fin 36) (v : Label → K) :
    totalEquiv K ((pcurvMatrix ι m).mulVec v) =
      ((0 : Upper K), (splitBlock ι m).mulVec (totalEquiv K v).1) := by
  have hu (s : Label) (i : Fin 32) : pcurvMatrix ι m (.inl i) s = 0 := by
    by_contra hn
    have hne : pcurvEntry p m (.inl i) s ≠ 0 := fun hz => hn (by simp [pcurvMatrix, hz])
    have hsup := (pcurvEntry_split_support hp hs m (.inl i) s).mp hne
    cases s <;> exact hsup
  have hl (i j : Fin 16) : pcurvMatrix ι m (.inr j) (.inr i) = 0 := by
    by_contra hn
    have hne : pcurvEntry p m (.inr j) (.inr i) ≠ 0 := fun hz => hn (by simp [pcurvMatrix, hz])
    exact (pcurvEntry_split_support hp hs m (.inr j) (.inr i)).mp hne
  apply Prod.ext
  · funext i
    change (∑ s : Label, pcurvMatrix ι m (.inl i) s * v s) = 0
    simp only [hu, zero_mul, Finset.sum_const_zero]
  · funext j
    change (∑ s : Label, pcurvMatrix ι m (.inr j) s * v s) =
      ∑ i : Fin 32, pcurvMatrix ι m (.inr j) (.inl i) * v (.inl i)
    rw [Fintype.sum_sum_type]
    simp only [hl, zero_mul, Finset.sum_const_zero, add_zero]

theorem inert_action (ι : ZMod p →+* K) (hp : 6 < p) (hi : p ≡ 5 [MOD 6])
    (m : Fin 36) (v : Label → K) :
    totalEquiv K ((pcurvMatrix ι m).mulVec v) =
      ((inertBlock ι m).mulVec (totalEquiv K v).2, (0 : Lower K)) := by
  have hl (s : Label) (j : Fin 16) : pcurvMatrix ι m (.inr j) s = 0 := by
    by_contra hn
    have hne : pcurvEntry p m (.inr j) s ≠ 0 := fun hz => hn (by simp [pcurvMatrix, hz])
    have hsup := (pcurvEntry_inert_support hp hi m (.inr j) s).mp hne
    cases s <;> exact hsup
  have hu (i j : Fin 32) : pcurvMatrix ι m (.inl i) (.inl j) = 0 := by
    by_contra hn
    have hne : pcurvEntry p m (.inl i) (.inl j) ≠ 0 := fun hz => hn (by simp [pcurvMatrix, hz])
    exact (pcurvEntry_inert_support hp hi m (.inl i) (.inl j)).mp hne
  apply Prod.ext
  · funext i
    change (∑ s : Label, pcurvMatrix ι m (.inl i) s * v s) =
      ∑ j : Fin 16, pcurvMatrix ι m (.inl i) (.inr j) * v (.inr j)
    rw [Fintype.sum_sum_type]
    simp only [hu, zero_mul, Finset.sum_const_zero, zero_add]
  · funext j
    change (∑ s : Label, pcurvMatrix ι m (.inr j) s * v s) = 0
    simp only [hl, zero_mul, Finset.sum_const_zero]

theorem split_stable (ι : ZMod p →+* K) (hp : 6 < p) (hs : p ≡ 1 [MOD 6])
    (W : Submodule K (Label → K))
    (hW : ∀ m v, v ∈ W → (pcurvMatrix ι m).mulVec v ∈ W)
    (m : Fin 36) (x : Total K) (hx : x ∈ W.map (totalEquiv K).toLinearMap) :
    ((0 : Upper K), (splitBlock ι m).mulVec x.1) ∈ W.map (totalEquiv K).toLinearMap := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨(pcurvMatrix ι m).mulVec v, hW m v hv, split_action ι hp hs m v⟩

theorem inert_stable (ι : ZMod p →+* K) (hp : 6 < p) (hi : p ≡ 5 [MOD 6])
    (W : Submodule K (Label → K))
    (hW : ∀ m v, v ∈ W → (pcurvMatrix ι m).mulVec v ∈ W)
    (m : Fin 36) (x : Total K) (hx : x ∈ W.map (totalEquiv K).toLinearMap) :
    ((inertBlock ι m).mulVec x.2, (0 : Lower K)) ∈ W.map (totalEquiv K).toLinearMap := by
  obtain ⟨v, hv, rfl⟩ := hx
  exact ⟨(pcurvMatrix ι m).mulVec v, hW m v hv, inert_action ι hp hi m v⟩

theorem split_growth (ι : ZMod p →+* K) (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) :
    ForwardHalfGrowth K (splitBlock ι) := by
  apply weighted_forward_growth
  intro m i j
  change ι (pcurvEntry p m (.inr j) (.inl i)) ≠ 0 ↔ exponentEdge m i j
  rw [map_ne_zero]
  exact pcurvEntry_split_support hp hs m (.inr j) (.inl i)

theorem inert_growth (ι : ZMod p →+* K) (hp : 6 < p) (hi : p ≡ 5 [MOD 6]) :
    ReverseDoubleGrowth K (inertBlock ι) := by
  apply weighted_reverse_growth
  intro m i j
  change ι (pcurvEntry p m (.inl i) (.inr j)) ≠ 0 ↔ exponentEdge m i j
  rw [map_ne_zero]
  exact pcurvEntry_inert_support hp hi m (.inl i) (.inr j)

/-- Combined two-prime asymmetric `(32, 16)` dichotomy for the actual normalized Fermat
`p`-curvature matrices at a split prime `p ≡ 1 [MOD 6]` and an inert prime `q ≡ 5 [MOD 6]`. -/
theorem opposite_prime_dichotomy {L : Type*} [Field L] {q : ℕ} [Fact q.Prime]
    (ι : ZMod p →+* K) (κ : ZMod q →+* L)
    (hp : 6 < p) (hs : p ≡ 1 [MOD 6]) (hq : 6 < q) (hi : q ≡ 5 [MOD 6])
    (W : Submodule K (Label → K)) (W' : Submodule L (Label → L))
    (hW : ∀ m v, v ∈ W → (pcurvMatrix ι m).mulVec v ∈ W)
    (hW' : ∀ m v, v ∈ W' → (pcurvMatrix κ m).mulVec v ∈ W')
    (hprofile : rankProfile K (W.map (totalEquiv K).toLinearMap) =
      rankProfile L (W'.map (totalEquiv L).toLinearMap)) :
    (W.map (totalEquiv K).toLinearMap = ⊥ ∧ W'.map (totalEquiv L).toLinearMap = ⊥) ∨
      (W.map (totalEquiv K).toLinearMap = ⊤ ∧ W'.map (totalEquiv L).toLinearMap = ⊤) :=
  nonsplit_dichotomy K (split_growth ι hp hs) (inert_growth κ hq hi)
    (W.map (totalEquiv K).toLinearMap) (W'.map (totalEquiv L).toLinearMap)
    (split_stable ι hp hs W hW) (inert_stable κ hq hi W' hW') hprofile

end OppositePrimeDichotomy

end FptFermatPcurv


