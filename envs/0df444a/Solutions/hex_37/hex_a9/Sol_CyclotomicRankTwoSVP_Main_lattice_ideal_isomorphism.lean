-- Prove2me | solution 1 for CyclotomicRankTwoSVP.Main.lattice_ideal_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T18:15:05.487545+00:00
-- url     : https://prove2.me/submissions/4c34ca87-b32a-4079-9cce-c526a30f0f71

import Mathlib
import Definitions.hex_8e.hex_b2.Def_CyclotomicRankTwoSVP_Main_Arithmetic
import Theorems.hex_21.hex_c8.Thm_CyclotomicRankTwoSVP_Main_coefficient_inner_product

open scoped BigOperators
open CyclotomicRankTwoSVP.Main

namespace CR2RSSquared

theorem esymm_eq_of_psum {R : Type*} [Field R] {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (x : σ → R) (y : τ → R) (k : ℕ) (hk : ∀ j : ℕ, 0 < j → j < k → (j : R) ≠ 0)
    (hp : ∀ j, 0 < j → j < k → ∑ i, x i ^ j = ∑ i, y i ^ j) :
    ∀ j, j < k → (Finset.univ.val.map x).esymm j = (Finset.univ.val.map y).esymm j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [Multiset.esymm]
    · have hx := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum σ R j)
      have hy := congrArg (MvPolynomial.aeval y) (MvPolynomial.mul_esymm_eq_sum τ R j)
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
        MvPolynomial.aeval_X] at hx hy
      have hrhs : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
            (-1 : R) ^ a.1 * (Finset.univ.val.map x).esymm a.1 * ∑ i, x i ^ a.2 =
          ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
            (-1 : R) ^ a.1 * (Finset.univ.val.map y).esymm a.1 * ∑ i, y i ^ a.2 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
        rw [ih a.1 ha.2 (by omega), hp a.2 (by omega) (by omega)]
      have h := hx.trans (hrhs ▸ hy.symm)
      exact mul_left_cancel₀ (hk j hj0 hj) h

theorem key (q k : ℕ) [Fact q.Prime] (hkq : 2 * k ≤ q) (hk : 1 ≤ k)
    (z : ZMod q → ℤ) (hz : syndrome k z = 0) (hsum : ∑ a, (z a).natAbs < 2 * k) : z = 0 := by
  classical
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  set P : ZMod q → ℕ := fun a => (z a).toNat with hPdef
  set M : ZMod q → ℕ := fun a => (-z a).toNat with hMdef
  have hzPM : ∀ a, z a = (P a : ℤ) - M a := by intro a; simp only [P, M]; omega
  have habs : ∀ a, (z a).natAbs = P a + M a := by intro a; simp only [P, M]; omega
  let x : (Σ a : ZMod q, Fin (P a)) → ZMod q := fun p => p.1
  let y : (Σ a : ZMod q, Fin (M a)) → ZMod q := fun p => p.1
  have hpow : ∀ j : ℕ, j < k → ∑ i, x i ^ j = ∑ i, y i ^ j := by
    intro j hj
    have h := congrFun hz ⟨j, hj⟩
    simp only [syndrome, Pi.zero_apply] at h
    simp only [x, y, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hzPM a]; push_cast; ring
  have hcx : Fintype.card (Σ a : ZMod q, Fin (P a)) = ∑ a, P a := by simp
  have hcy : Fintype.card (Σ a : ZMod q, Fin (M a)) = ∑ a, M a := by simp
  have hPM : ∑ a, P a + ∑ a, M a < 2 * k := by
    rw [← Finset.sum_add_distrib]; simpa [habs] using hsum
  have hcard : ∑ a, P a = ∑ a, M a := by
    have h0 := hpow 0 (by omega)
    simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcx,
      hcy] at h0
    rw [ZMod.natCast_eq_natCast_iff'] at h0
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h0
  have hes := esymm_eq_of_psum x y k
    (fun j hj0 hjk h => by
      rw [ZMod.natCast_eq_zero_iff] at h
      exact absurd (Nat.le_of_dvd hj0 h) (by omega))
    (fun j _ hj => hpow j hj)
  have hpoly : ((Finset.univ.val.map x).map fun t => Polynomial.X - Polynomial.C t).prod =
      ((Finset.univ.val.map y).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, hcx, hcy, hcard]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hes j (by omega)]
  have hm : Finset.univ.val.map x = Finset.univ.val.map y := by
    have := congrArg Polynomial.roots hpoly
    rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this
  funext a
  by_contra hne
  simp only [Pi.zero_apply] at hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hMa : 0 < M a := by simp only [M]; omega
    have hmem : a ∈ Finset.univ.val.map y :=
      Multiset.mem_map.mpr ⟨⟨a, ⟨0, hMa⟩⟩, Finset.mem_univ _, rfl⟩
    rw [← hm, Multiset.mem_map] at hmem
    obtain ⟨⟨b, i⟩, _, hb⟩ := hmem
    simp only [x] at hb
    subst hb
    have := i.isLt
    simp only [P] at this
    omega
  · have hPa : 0 < P a := by simp only [P]; omega
    have hmem : a ∈ Finset.univ.val.map x :=
      Multiset.mem_map.mpr ⟨⟨a, ⟨0, hPa⟩⟩, Finset.mem_univ _, rfl⟩
    rw [hm, Multiset.mem_map] at hmem
    obtain ⟨⟨b, i⟩, _, hb⟩ := hmem
    simp only [y] at hb
    subst hb
    have := i.isLt
    simp only [M] at this
    omega


theorem rs_min (q k : ℕ) [Fact q.Prime] (hk : 1 ≤ k) (hkq : 2 * k ≤ q) :
    CyclotomicRankTwoSVP.Main.firstSquared CyclotomicRankTwoSVP.Main.coeffNorm
      (CyclotomicRankTwoSVP.Main.RSLattice q k : Set (ZMod q → ℤ)) ≥ 2 * k := by
  classical
  apply le_csInf
  · refine ⟨_, Pi.single 0 (q : ℤ), ?_, ?_, rfl⟩
    · show syndrome k _ = 0
      funext j
      simp [syndrome, Pi.single_apply]
    · intro h
      have := congrFun h 0
      simp only [Pi.single_eq_same, Pi.zero_apply, Nat.cast_eq_zero] at this
      exact (Fact.out : q.Prime).ne_zero this
  · rintro t ⟨v, hv, hv0, rfl⟩
    by_contra hlt
    push Not at hlt
    apply hv0
    apply key q k hkq hk v hv
    have hle : (∑ a, ((v a).natAbs : ℝ)) ≤ coeffNorm v := by
      unfold coeffNorm
      apply Finset.sum_le_sum
      intro a _
      have := Int.natAbs_le_self_sq (v a)
      rw [Nat.cast_natAbs]
      exact_mod_cast this
    exact_mod_cast (lt_of_le_of_lt hle hlt)

end CR2RSSquared

namespace CRLII

open Polynomial

variable {q : ℕ} [hp : Fact q.Prime]

instance cycInst : IsCyclotomicExtension {q} ℚ (K q) := by
  haveI : NeZero (q : ℚ) := ⟨Nat.cast_ne_zero.mpr hp.out.ne_zero⟩
  exact CyclotomicField.isCyclotomicExtension q ℚ

lemma zeta_prim : IsPrimitiveRoot (zeta q) q := by
  have hq0 : q ≠ 0 := hp.out.ne_zero
  unfold zeta
  rw [dif_neg hq0]
  exact IsCyclotomicExtension.zeta_spec q ℚ (K q)

noncomputable def zO (q : ℕ) : OK q := ⟨zeta q, Algebra.subset_adjoin rfl⟩

lemma zO_prim : IsPrimitiveRoot (zO q) q :=
  IsPrimitiveRoot.of_map_of_injective (f := (OK q).val) (by exact zeta_prim) Subtype.val_injective

lemma q_dvd : (zO q - 1) ^ (q - 1) ∣ (q : OK q) := by
  have h := eval_one_cyclotomic_prime (R := OK q) (p := q)
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots zO_prim, eval_prod] at h
  rw [← h, ← Nat.totient_prime hp.out, ← zO_prim.card_primitiveRoots, ← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro μ hμ
  have hμ' : IsPrimitiveRoot μ q := (mem_primitiveRoots hp.out.pos).mp hμ
  obtain ⟨i, -, rfl⟩ := zO_prim.eq_pow_of_pow_eq_one hμ'.pow_eq_one
  simp only [eval_sub, eval_X, eval_C]
  rw [show (1 : OK q) - zO q ^ i = -(zO q ^ i - 1) by ring, dvd_neg]
  simpa using sub_dvd_pow_sub_pow (zO q) 1 i

lemma not_unit : ¬ IsUnit (zO q - 1) := by
  intro hu
  obtain ⟨b, hb⟩ := hu.exists_right_inv
  have hζ : IsPrimitiveRoot (zeta q) q := zeta_prim
  have hint : OK q ≤ integralClosure ℤ (K q) :=
    adjoin_le_integralClosure (hζ.isIntegral hp.out.pos)
  let b' : NumberField.RingOfIntegers (K q) := ⟨b, hint b.2⟩
  apply (hζ.zeta_sub_one_prime').not_unit
  refine IsUnit.of_mul_eq_one b' ?_
  apply NumberField.RingOfIntegers.ext
  have := congrArg Subtype.val hb
  simp only [zO] at this
  exact this

lemma int_dvd (c : ℤ) (h : (zO q - 1) ∣ (c : OK q)) : (q : ℤ) ∣ c := by
  by_contra hc
  have hpz : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  obtain ⟨u, v, huv⟩ := (Irreducible.coprime_iff_not_dvd hpz.irreducible).mpr hc
  apply not_unit (q := q)
  apply isUnit_of_dvd_one
  have h1 : (zO q - 1) ∣ (q : OK q) :=
    dvd_trans (dvd_pow_self _ (by have := hp.out.two_le; omega)) q_dvd
  have h2 : (zO q - 1) ∣ (u : OK q) * q + v * c :=
    dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h _)
  have h3 : (u : OK q) * q + v * c = 1 := by exact_mod_cast huv
  rwa [h3] at h2

def dd (z : ZMod q → ℤ) (n : ℕ) : ℤ := ∑ a, z a * (a.val.choose n : ℤ)

lemma pow_expand {R : Type*} [CommRing R] (a : ℕ) (ha : a < q) (x : R) :
    (x + 1) ^ a = ∑ n ∈ Finset.range q, (a.choose n : R) * x ^ n := by
  rw [add_pow]
  have : ∑ m ∈ Finset.range (a + 1), x ^ m * 1 ^ (a - m) * (a.choose m : R) =
      ∑ n ∈ Finset.range (a + 1), (a.choose n : R) * x ^ n :=
    Finset.sum_congr rfl (fun n _ => by rw [one_pow]; ring)
  rw [this]
  apply Finset.sum_subset
  · intro n hn; simp only [Finset.mem_range] at hn ⊢; omega
  · intro n _ hn'
    simp only [Finset.mem_range] at hn'
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

noncomputable def EE (z : ZMod q → ℤ) : OK q :=
  ∑ n ∈ Finset.range q, (dd z n : OK q) * (zO q - 1) ^ n

lemma evalZ_eq (z : ZMod q → ℤ) : evalZ z = ((EE z : OK q) : K q) := by
  have h : ∀ a : ZMod q, zeta q ^ a.val =
      ∑ n ∈ Finset.range q, (a.val.choose n : K q) * (zeta q - 1) ^ n := fun a => by
    have := pow_expand (q := q) a.val (ZMod.val_lt a) (zeta q - 1)
    simpa using this
  simp only [evalZ, EE, dd]
  push_cast
  simp only [zO]
  simp_rw [h, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => by ring

lemma mem_ideal (k : ℕ) (v : K q) :
    v ∈ idealGroup q k ↔ ∃ r : OK q, v = (((zO q - 1) ^ k * r : OK q) : K q) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨(-1) ^ k * ⟨r, hr⟩, ?_⟩
    simp only [pi, zO]
    push_cast
    rw [show (1 : K q) - zeta q = -1 * (zeta q - 1) by ring, mul_pow]
    ring
  · rintro ⟨r, rfl⟩
    refine ⟨(((-1) ^ k * r : OK q) : K q), ((-1) ^ k * r : OK q).2, ?_⟩
    simp only [pi, zO]
    push_cast
    rw [show (zeta q : K q) - 1 = -1 * (1 - zeta q) by ring, mul_pow]
    ring_nf

lemma ideal_iff_dd (k : ℕ) (hkq : k < q) (z : ZMod q → ℤ) :
    evalZ z ∈ idealGroup q k ↔ ∀ n < k, (q : ℤ) ∣ dd z n := by
  set y : OK q := zO q - 1 with hy
  have hy0 : y ≠ 0 := sub_ne_zero.mpr (zO_prim.ne_one hp.out.one_lt)
  have hqd : ∀ m, m ≤ q - 1 → ∀ c : ℤ, (q : ℤ) ∣ c → y ^ m ∣ (c : OK q) := by
    rintro m hm c ⟨t, rfl⟩
    push_cast
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow _ hm) q_dvd) _
  have hiff : evalZ z ∈ idealGroup q k ↔ y ^ k ∣ EE z := by
    rw [mem_ideal, evalZ_eq]
    constructor
    · rintro ⟨r, hr⟩; exact ⟨r, Subtype.val_injective hr⟩
    · rintro ⟨r, hr⟩; exact ⟨r, by rw [hr]⟩
  rw [hiff]
  constructor
  · intro hdvd n hn
    induction n using Nat.strong_induction_on with
    | _ j ih =>
      have hj1 : y ^ (j + 1) ∣ EE z - (dd z j : OK q) * y ^ j := by
        simp only [EE]
        rw [← Finset.add_sum_erase (Finset.range q) _ (Finset.mem_range.mpr (by omega : j < q)),
          add_sub_cancel_left]
        apply Finset.dvd_sum
        intro n hn'
        rw [Finset.mem_erase, Finset.mem_range] at hn'
        rcases lt_or_gt_of_ne hn'.1 with h | h
        · exact dvd_mul_of_dvd_left (hqd _ (by omega) _ (ih n h (by omega))) _
        · exact dvd_mul_of_dvd_right (pow_dvd_pow _ h) _
      have hE : y ^ (j + 1) ∣ EE z := dvd_trans (pow_dvd_pow _ (by omega)) hdvd
      have h3 : y ^ j * y ∣ y ^ j * (dd z j : OK q) := by
        have := dvd_sub hE hj1
        rw [sub_sub_cancel, pow_succ, mul_comm (dd z j : OK q)] at this
        exact this
      exact int_dvd _ ((mul_dvd_mul_iff_left (pow_ne_zero _ hy0)).mp h3)
  · intro hd
    apply Finset.dvd_sum
    intro n hn
    rw [Finset.mem_range] at hn
    by_cases h : n < k
    · exact dvd_mul_of_dvd_left (hqd _ (by omega) _ (hd n h)) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _

def SS (z : ZMod q → ℤ) (P : (ZMod q)[X]) : ZMod q := ∑ a, (z a : ZMod q) * P.eval a

lemma SS_add (z : ZMod q → ℤ) (P Q : (ZMod q)[X]) : SS z (P + Q) = SS z P + SS z Q := by
  simp only [SS, eval_add, mul_add, Finset.sum_add_distrib]

lemma SS_C_mul (z : ZMod q → ℤ) (c : ZMod q) (P : (ZMod q)[X]) :
    SS z (C c * P) = c * SS z P := by
  simp only [SS, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma SS_sum (z : ZMod q → ℤ) (s : Finset ℕ) (f : ℕ → (ZMod q)[X]) :
    SS z (∑ i ∈ s, f i) = ∑ i ∈ s, SS z (f i) := by
  simp only [SS, eval_finset_sum, Finset.mul_sum]
  exact Finset.sum_comm

lemma SS_desc (z : ZMod q → ℤ) (n : ℕ) :
    SS z (descPochhammer (ZMod q) n) = (n.factorial : ZMod q) * (dd z n : ZMod q) := by
  simp only [SS, dd]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (descPochhammer (ZMod q) n).eval a = (a.val.descFactorial n : ZMod q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact descPochhammer_eval_eq_descFactorial _ _ _
  rw [this, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

lemma syn_iff (k : ℕ) (hkq : k ≤ q) (z : ZMod q → ℤ) :
    syndrome k z = 0 ↔ ∀ n < k, (q : ℤ) ∣ dd z n := by
  have hfac : ∀ n < q, (n.factorial : ZMod q) ≠ 0 := by
    intro n hn h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd ((hp.out.dvd_factorial).mp h) (by omega)
  constructor
  · intro hs n hn
    have hP : ∀ P : (ZMod q)[X], P.natDegree < k → SS z P = 0 := by
      intro P hP
      rw [P.as_sum_range_C_mul_X_pow, SS_sum]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      rw [SS_C_mul]
      have := congrFun hs ⟨i, by omega⟩
      simp only [syndrome, Pi.zero_apply] at this
      simp [SS, this]
    have := hP _ (by rw [descPochhammer_natDegree]; exact hn)
    rw [SS_desc] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hfac n (by omega))
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  · intro hd
    have key : ∀ m, m < k → ∀ P : (ZMod q)[X], P.natDegree ≤ m → SS z P = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm P hP
        rw [eq_C_of_natDegree_le_zero hP,
          show C (P.coeff 0) = C (P.coeff 0) * descPochhammer (ZMod q) 0 by simp,
          SS_C_mul, SS_desc, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd 0 hm)]
        simp
      | succ m ih =>
        intro hm P hP
        set c := P.coeff (m + 1)
        have hQ : (P - C c * descPochhammer (ZMod q) (m + 1)).natDegree ≤ m := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [coeff_sub, coeff_C_mul]
          rcases (show N = m + 1 ∨ m + 1 < N by omega) with rfl | h
          · have h1 : (descPochhammer (ZMod q) (m + 1)).coeff (m + 1) = 1 := by
              have := monic_descPochhammer (ZMod q) (m + 1)
              rw [Monic, leadingCoeff, descPochhammer_natDegree] at this
              exact this
            rw [h1]; simp [c]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega),
              coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega)]
            simp
        have h2 := ih (by omega) _ hQ
        have e : P = (P - C c * descPochhammer (ZMod q) (m + 1)) +
            C c * descPochhammer (ZMod q) (m + 1) := by ring
        rw [e, SS_add, h2, SS_C_mul, SS_desc,
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd _ hm)]
        simp
    funext j
    have := key j.val j.isLt (X ^ j.val) (by simp)
    simpa [SS, syndrome] using this

lemma sum_zeta : ∑ a : ZMod q, zeta q ^ a.val = 0 := by
  have : ∑ a : ZMod q, zeta q ^ a.val = ∑ i ∈ Finset.range q, zeta q ^ i := by
    apply Finset.sum_nbij (fun a : ZMod q => a.val)
    · intro a _; simp [ZMod.val_lt]
    · intro a _ b _ h; exact ZMod.val_injective q h
    · intro i hi
      simp only [Finset.coe_range, Set.mem_Iio] at hi
      exact ⟨(i : ZMod q), by simp, ZMod.val_cast_of_lt hi⟩
    · intro a _; rfl
  rw [this]
  exact zeta_prim.geom_sum_eq_zero hp.out.one_lt

lemma zeta_pow_mod (i : ℕ) : zeta q ^ ((i : ZMod q).val) = zeta q ^ i := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div i q, pow_add, pow_mul, zeta_prim.pow_eq_one, one_pow, mul_one]

lemma rep (r : K q) (hr : r ∈ OK q) : ∃ z : ZMod q → ℤ, evalZ z = r := by
  rw [OK, Algebra.adjoin_singleton_eq_range_aeval] at hr
  obtain ⟨g, rfl⟩ := hr
  refine ⟨fun a => ∑ i ∈ Finset.range (g.natDegree + 1),
    if ((i : ZMod q) = a) then g.coeff i else 0, ?_⟩
  change _ = aeval (zeta q) g
  rw [aeval_eq_sum_range]
  simp only [evalZ]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [apply_ite (fun x : ℤ => (x : K q)), Int.cast_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, zeta_pow_mod, zsmul_eq_mul]

lemma evalZ_add (z w : ZMod q → ℤ) : evalZ (z + w) = evalZ z + evalZ w := by
  simp [evalZ, add_mul, Finset.sum_add_distrib]

lemma evalZ_zero : evalZ (0 : ZMod q → ℤ) = 0 := by simp [evalZ]

end CRLII

theorem solution (q k : ℕ) [Fact q.Prime]
    (hq : Odd q) (hk : 1 ≤ k) (hkq : 2 * k ≤ q) :
    (∃ e : CyclotomicRankTwoSVP.Main.zeroSumRS q k ≃+ CyclotomicRankTwoSVP.Main.idealGroup q k,
      ∀ z : CyclotomicRankTwoSVP.Main.zeroSumRS q k,
        (e z : CyclotomicRankTwoSVP.Main.K q) =
          CyclotomicRankTwoSVP.Main.evalZ (z : ZMod q → ℤ)) ∧
    CyclotomicRankTwoSVP.Main.firstSquared CyclotomicRankTwoSVP.Main.N
      (CyclotomicRankTwoSVP.Main.idealSet q k) ≥ 2 * k * q := by
  classical
  have hp : q.Prime := Fact.out
  have hkq' : k < q := by omega
  have memZ : ∀ z : zeroSumRS q k, syndrome k z.1 = 0 ∧ coeffSum z.1 = 0 := fun z =>
    AddSubgroup.mem_inf.mp z.2
  let f : zeroSumRS q k →+ idealGroup q k :=
    { toFun := fun z => ⟨evalZ z.1, (CRLII.ideal_iff_dd k hkq' _).mpr
        ((CRLII.syn_iff k (by omega) _).mp (memZ z).1)⟩
      map_zero' := by ext; simp [CRLII.evalZ_zero]
      map_add' := by intro z w; ext; simp [CRLII.evalZ_add] }
  have hNf := fun z => ((coefficient_inner_product q hq).2 z).1
  have hzero : ∀ u : zeroSumRS q k, evalZ u.1 = 0 → u = 0 := by
    intro u hu
    have h := hNf u.1
    rw [hu, (memZ u).2] at h
    have hN0 : N (0 : K q) = 0 := by simp [N]
    rw [hN0] at h
    have hc : coeffNorm u.1 = 0 := by
      have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have : (q : ℝ) * coeffNorm u.1 = 0 := by push_cast at h; linarith
      exact (mul_eq_zero.mp this).resolve_left hq0
    unfold coeffNorm at hc
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg _)] at hc
    ext a
    have := hc a (Finset.mem_univ _)
    simpa using this
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact hzero u (congrArg Subtype.val hu)
  have hsurj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    have hvO : v ∈ OK q := by
      obtain ⟨r, rfl⟩ := (CRLII.mem_ideal k v).mp hv
      exact Subtype.prop _
    obtain ⟨z, rfl⟩ := CRLII.rep v hvO
    have hsyn := (CRLII.syn_iff k (by omega) z).mpr ((CRLII.ideal_iff_dd k hkq' z).mp hv)
    have hdvd : (q : ℤ) ∣ coeffSum z := by
      have := congrFun hsyn ⟨0, by omega⟩
      simp only [syndrome, pow_zero, mul_one, Pi.zero_apply] at this
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simpa [coeffSum] using this
    obtain ⟨m, hm⟩ := hdvd
    set z' : ZMod q → ℤ := fun a => z a - m
    have hev : evalZ z' = evalZ z := by
      simp only [evalZ, z']
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, CRLII.sum_zeta, mul_zero,
        sub_zero]
    have hsum : coeffSum z' = 0 := by
      simp only [coeffSum, z', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul]
      rw [← coeffSum, hm]; ring
    have hsyn' : syndrome k z' = 0 :=
      (CRLII.syn_iff k (by omega) z').mpr ((CRLII.ideal_iff_dd k hkq' z').mp (hev ▸ hv))
    exact ⟨⟨z', AddSubgroup.mem_inf.mpr ⟨hsyn', hsum⟩⟩, Subtype.ext hev⟩
  refine ⟨⟨AddEquiv.ofBijective f ⟨hinj, hsurj⟩, fun z => rfl⟩, ?_⟩
  have hrs := CR2RSSquared.rs_min q k hk hkq
  unfold firstSquared
  apply le_csInf
  · have hpi : pi q ≠ 0 := sub_ne_zero.mpr (CRLII.zeta_prim.ne_one hp.one_lt).symm
    exact ⟨_, pi q ^ k * 1, ⟨1, (OK q).one_mem, rfl⟩, by simp [hpi], rfl⟩
  · rintro t ⟨v, hv, hv0, rfl⟩
    obtain ⟨u, hu⟩ := hsurj ⟨v, hv⟩
    have hev : evalZ u.1 = v := congrArg Subtype.val hu
    have hu0 : u.1 ≠ 0 := by
      intro h; apply hv0; rw [← hev, h, CRLII.evalZ_zero]
    have hle : firstSquared coeffNorm (RSLattice q k : Set (ZMod q → ℤ)) ≤ coeffNorm u.1 :=
      csInf_le ⟨0, by rintro s ⟨w, -, -, rfl⟩; exact Finset.sum_nonneg fun a _ => sq_nonneg _⟩
        ⟨u.1, (AddSubgroup.mem_inf.mp u.2).1, hu0, rfl⟩
    have h := hNf u.1
    rw [hev, (memZ u).2] at h
    rw [h]
    have hq0 : (0 : ℝ) ≤ q := by positivity
    push_cast
    nlinarith
