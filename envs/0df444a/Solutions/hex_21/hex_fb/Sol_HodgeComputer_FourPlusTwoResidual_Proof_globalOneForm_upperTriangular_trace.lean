-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_upperTriangular_trace
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T15:59:38.949676+00:00
-- url     : https://prove2.me/submissions/797ef26c-11e4-48e8-8c44-4daff521f05c

import Definitions.hex_02.hex_52.Def_HodgeComputerFPT_GlobalOneForm_BezoutianAPI
import Definitions.hex_58.hex_46.Def_HodgeComputerFormal_ExteriorAlgebraCompat

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Polynomial IntermediateField

namespace FptGlobalOneForm

section UpperTriangularTraceProof

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => by fin_cases i <;> assumption⟩

private lemma poly_finset_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private lemma det_fin_four_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul,
    Fin.val_two, show (-1 : R) ^ 2 = 1 by ring,
    Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 by decide,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 by decide]
  norm_num [Fin.lt_def]
  ring

/-! ### 2.2 Nilpotent Power-Quotient & Upper-Triangular Trace Bridge (`laurentTraceRes = algRes`) -/

/-- Auxiliary polynomial `Q^*(P, d, K) = ∑_{k=0}^{K-1} (X^d)^{K-1-k} (X^d - P)^k`, satisfying
`P * Q^* = X^{d K} - (X^d - P)^K`. -/
def powQuot {R : Type*} [CommRing R] (P : Polynomial R) (d K : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range K, (Polynomial.X ^ d) ^ (K - 1 - k) * (Polynomial.X ^ d - P) ^ k

lemma mul_powQuot_eq {R : Type*} [CommRing R] (P : Polynomial R) (d K : ℕ) (hK : 1 ≤ K) :
    P * powQuot P d K = Polynomial.X ^ (d * K) - (Polynomial.X ^ d - P) ^ K := by
  let a : Polynomial R := Polynomial.X ^ d
  let b : Polynomial R := Polynomial.X ^ d - P
  have hP : P = a - b := by dsimp only [a, b]; ring
  have ha : Polynomial.X ^ (d * K) = a ^ K := by dsimp only [a]; rw [pow_mul]
  have hQ : powQuot P d K = ∑ k ∈ Finset.range K, a ^ (K - 1 - k) * b ^ k := rfl
  have hsub : Polynomial.X ^ d - P = b := rfl
  rw [hQ, ha, hsub, hP]
  rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range K, a * (a ^ (K - 1 - k) * b ^ k) =
      ∑ k ∈ Finset.range K, a ^ (K - k) * b ^ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < K := Finset.mem_range.mp hk
    have heq : K - 1 - k + 1 = K - k := by omega
    rw [← mul_assoc, ← pow_succ', heq]
  have h2 : ∑ k ∈ Finset.range K, b * (a ^ (K - 1 - k) * b ^ k) =
      ∑ k ∈ Finset.range K, a ^ (K - 1 - k) * b ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ']; ring
  rw [h1, h2]
  have hK' : K = (K - 1) + 1 := by omega
  conv_lhs =>
    arg 1
    rw [hK', Finset.sum_range_succ']
  conv_lhs =>
    arg 2
    rw [hK', Finset.sum_range_succ]
  simp only [Nat.sub_zero, pow_zero, mul_one, Nat.sub_self, one_mul,
    show (K - 1) + 1 - 1 = K - 1 by omega]
  have hshift : ∑ k ∈ Finset.range (K - 1), a ^ (K - 1 + 1 - (k + 1)) * b ^ (k + 1) =
      ∑ k ∈ Finset.range (K - 1), a ^ (K - 1 - k) * b ^ (k + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 2; omega
  rw [hshift, ← hK']
  ring

/-- **10-Line Nilpotent Power-Quotient Coefficient Lemma:**
Over ANY commutative ring `R` and ideal `J : Ideal R`, if `P : R[X]` is monic of degree `d ≥ 1`
such that every coefficient of `(X^d - P)^K` lies in `J` (`1 ≤ K`), then for EVERY `g : R[X]`:
`(g * powQuot P d K).coeff (d * K - 1) - (g %ₘ P).coeff (d - 1) ∈ J`! -/
theorem coeff_mul_powQuot_sub_modByMonic_mem {R : Type*} [CommRing R] {J : Ideal R}
    {P : Polynomial R} (hP : P.Monic) {d K : ℕ} (hd_eq : P.natDegree = d) (hd : 1 ≤ d)
    (hK : 1 ≤ K) (hJ : ∀ m : ℕ, ((Polynomial.X ^ d - P) ^ K).coeff m ∈ J)
    (g : Polynomial R) :
    (g * powQuot P d K).coeff (d * K - 1) - (g %ₘ P).coeff (d - 1) ∈ J := by
  by_cases hnt : Nontrivial R
  swap
  · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp hnt
    rw [Subsingleton.elim ((g * powQuot P d K).coeff (d * K - 1) - (g %ₘ P).coeff (d - 1)) 0]
    exact J.zero_mem
  let q := g /ₘ P
  let r := g %ₘ P
  have hdiv : g = r + P * q := (Polynomial.modByMonic_add_div g P).symm
  have hsplit : g * powQuot P d K =
      q * Polynomial.X ^ (d * K) - q * (Polynomial.X ^ d - P) ^ K + r * powQuot P d K := by
    conv_lhs => rw [hdiv]
    have hmul := mul_powQuot_eq P d K hK
    calc (r + P * q) * powQuot P d K
        = r * powQuot P d K + q * (P * powQuot P d K) := by ring
      _ = r * powQuot P d K + q * (Polynomial.X ^ (d * K) - (Polynomial.X ^ d - P) ^ K) := by rw [hmul]
      _ = q * Polynomial.X ^ (d * K) - q * (Polynomial.X ^ d - P) ^ K + r * powQuot P d K := by ring
  rw [hsplit, Polynomial.coeff_add, Polynomial.coeff_sub]
  -- 1. `(q * X^{d*K}).coeff (d*K - 1) = 0`:
  have hqX : (q * Polynomial.X ^ (d * K)).coeff (d * K - 1) = 0 := by
    rw [Polynomial.coeff_mul_X_pow']
    have hlt : d * K - 1 < d * K := Nat.sub_lt (Nat.mul_pos hd hK) Nat.one_pos
    exact ite_eq_right_iff.mpr fun h => (Nat.not_le_of_lt hlt h).elim
  -- 2. `(q * (X^d - P)^K).coeff (d*K - 1) ∈ J`:
  have hqR : (q * (Polynomial.X ^ d - P) ^ K).coeff (d * K - 1) ∈ J := by
    rw [Polynomial.coeff_mul]
    exact J.sum_mem fun ab _ => J.mul_mem_left _ (hJ ab.2)
  -- 3. `(r * powQuot P d K).coeff (d*K - 1) = r.coeff (d - 1)`:
  have hr_deg : r.degree < (d : WithBot ℕ) := by
    rw [← hd_eq, ← Polynomial.degree_eq_natDegree hP.ne_zero]
    exact Polynomial.degree_modByMonic_lt g hP
  have hR_deg : (Polynomial.X ^ d - P).degree < (d : WithBot ℕ) := by
    by_cases h0 : Polynomial.X ^ d - P = 0
    · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
    · refine lt_of_le_of_ne ?_ ?_
      · refine Polynomial.degree_sub_le _ _ |>.trans (max_le ?_ ?_)
        · exact Polynomial.degree_X_pow_le d
        · rw [Polynomial.degree_eq_natDegree hP.ne_zero, hd_eq]
      · intro heq
        have hnat : (Polynomial.X ^ d - P).natDegree = d :=
          Polynomial.natDegree_eq_of_degree_eq_some heq
        have hlc : (Polynomial.X ^ d - P).coeff d = 0 := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, ← hd_eq, Polynomial.coeff_natDegree,
            hP.leadingCoeff, sub_self]
        have hlc' : (Polynomial.X ^ d - P).leadingCoeff = 0 := by
          rw [Polynomial.leadingCoeff, hnat]; exact hlc
        exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc')
  have hrQ : (r * powQuot P d K).coeff (d * K - 1) = r.coeff (d - 1) := by
    rw [powQuot, Finset.mul_sum]
    change Polynomial.lcoeff R (d * K - 1)
      (∑ k ∈ Finset.range K, r * ((Polynomial.X ^ d) ^ (K - 1 - k) * (Polynomial.X ^ d - P) ^ k)) = r.coeff (d - 1)
    rw [map_sum]
    change ∑ k ∈ Finset.range K,
      (r * ((Polynomial.X ^ d) ^ (K - 1 - k) * (Polynomial.X ^ d - P) ^ k)).coeff (d * K - 1) = r.coeff (d - 1)
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, pow_zero, mul_one, ← pow_mul]
      rw [Polynomial.coeff_mul_X_pow']
      have hge : d * (K - 1) ≤ d * K - 1 := by
        have h1 : d * (K - 1) + d = d * K := by rw [← mul_add_one, Nat.sub_add_cancel hK]
        omega
      rw [ite_eq_left_iff.mpr fun h => (h hge).elim]
      congr 1
      have h1 : d * (K - 1) + d = d * K := by rw [← mul_add_one, Nat.sub_add_cancel hK]
      omega
    · intro k hk hk0
      have hk_lt : k < K := Finset.mem_range.mp hk
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      apply Polynomial.coeff_eq_zero_of_degree_lt
      have hdeg_r : r.degree < (d : WithBot ℕ) := hr_deg
      have hdeg_pow : ((Polynomial.X ^ d - P) ^ k).degree ≤ ((k * (d - 1) : ℕ) : WithBot ℕ) := by
        have h1 : (Polynomial.X ^ d - P).degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
          by_cases h0 : Polynomial.X ^ d - P = 0
          · rw [h0, Polynomial.degree_zero]; exact bot_le
          · rw [Polynomial.degree_eq_natDegree h0] at hR_deg ⊢
            have hlt : (Polynomial.X ^ d - P).natDegree < d := Nat.cast_lt.mp hR_deg
            exact Nat.cast_le.mpr (by omega)
        calc ((Polynomial.X ^ d - P) ^ k).degree
            ≤ k • (Polynomial.X ^ d - P).degree := Polynomial.degree_pow_le _ k
          _ ≤ k • ((d - 1 : ℕ) : WithBot ℕ) := nsmul_le_nsmul_right h1 k
          _ = ((k * (d - 1) : ℕ) : WithBot ℕ) := by simp [nsmul_eq_mul]
      have hdeg_X : ((Polynomial.X ^ d : Polynomial R) ^ (K - 1 - k)).degree ≤
          ((d * (K - 1 - k) : ℕ) : WithBot ℕ) := by
        rw [← pow_mul]; exact Polynomial.degree_X_pow_le _
      have hdeg_prod : (r * ((Polynomial.X ^ d) ^ (K - 1 - k) * (Polynomial.X ^ d - P) ^ k)).degree <
          ((d + d * (K - 1 - k) + k * (d - 1) : ℕ) : WithBot ℕ) := by
        have hA : (r * (Polynomial.X ^ d) ^ (K - 1 - k)).degree <
            ((d + d * (K - 1 - k) : ℕ) : WithBot ℕ) := by
          calc (r * (Polynomial.X ^ d) ^ (K - 1 - k)).degree
              ≤ r.degree + ((Polynomial.X ^ d) ^ (K - 1 - k)).degree := Polynomial.degree_mul_le _ _
            _ ≤ r.degree + ((d * (K - 1 - k) : ℕ) : WithBot ℕ) := add_le_add (le_refl _) hdeg_X
            _ < (d : WithBot ℕ) + ((d * (K - 1 - k) : ℕ) : WithBot ℕ) :=
                WithBot.add_lt_add_right WithBot.coe_ne_bot hdeg_r
            _ = ((d + d * (K - 1 - k) : ℕ) : WithBot ℕ) := by norm_cast
        rw [← mul_assoc]
        calc (r * (Polynomial.X ^ d) ^ (K - 1 - k) * (Polynomial.X ^ d - P) ^ k).degree
            ≤ (r * (Polynomial.X ^ d) ^ (K - 1 - k)).degree + ((Polynomial.X ^ d - P) ^ k).degree :=
              Polynomial.degree_mul_le _ _
          _ ≤ (r * (Polynomial.X ^ d) ^ (K - 1 - k)).degree + ((k * (d - 1) : ℕ) : WithBot ℕ) :=
              add_le_add (le_refl _) hdeg_pow
          _ < ((d + d * (K - 1 - k) : ℕ) : WithBot ℕ) + ((k * (d - 1) : ℕ) : WithBot ℕ) :=
              WithBot.add_lt_add_right WithBot.coe_ne_bot hA
          _ = ((d + d * (K - 1 - k) + k * (d - 1) : ℕ) : WithBot ℕ) := by norm_cast
      refine lt_of_lt_of_le hdeg_prod (Nat.cast_le.mpr ?_)
      have hsub1 : d * (K - 1 - k) + d * k + d = d * K := by
        have : (K - 1 - k) + k + 1 = K := by omega
        calc d * (K - 1 - k) + d * k + d = d * ((K - 1 - k) + k + 1) := by ring
          _ = d * K := by rw [this]
      have hkd : k * (d - 1) + k = d * k := by
        have : (d - 1) + 1 = d := by omega
        calc k * (d - 1) + k = k * ((d - 1) + 1) := by ring
          _ = d * k := by rw [this, mul_comm]
      omega
    · intro h0; exact (h0 (Finset.mem_range.mpr hK)).elim
  rw [hqX, zero_sub, hrQ]
  have hsimp : -((q * (Polynomial.X ^ d - P) ^ K).coeff (d * K - 1)) + r.coeff (d - 1) - r.coeff (d - 1) =
      -((q * (Polynomial.X ^ d - P) ^ K).coeff (d * K - 1)) := by ring
  rw [hsimp]
  exact J.neg_mem hqR

/-- Evaluation `L[X₀, X₁] →+* L[X]` sending `X₀ ↦ 1` and `X₁ ↦ Polynomial.X`. -/
private noncomputable def eval01ToPoly (L : Type*) [CommRing L] :
    MvPolynomial (Fin 2) L →+* Polynomial L :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private lemma eval01ToPoly_coeff_of_homog {L : Type*} [CommRing L] {d : ℕ}
    {g : MvPolynomial (Fin 2) L} (hg : g.IsHomogeneous d) (k : ℕ) (hk : k ≤ d) :
    (eval01ToPoly L g).coeff k = g.coeff (Finsupp.single 0 (d - k) + Finsupp.single 1 k) := by
  classical
  have hmon : ∀ (e : Fin 2 →₀ ℕ) (c : L),
      eval01ToPoly L (MvPolynomial.monomial e c) = Polynomial.monomial (e 1) c := by
    intro e c
    dsimp only [eval01ToPoly]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two,
      map_mul, map_pow, map_pow]
    simp [Polynomial.C_mul_X_pow_eq_monomial]
  conv_lhs => rw [g.as_sum, map_sum]
  rw [poly_finset_sum_coeff]
  let e₀ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k) + Finsupp.single 1 k
  by_cases he₀ : e₀ ∈ g.support
  · rw [Finset.sum_eq_single e₀]
    · rw [hmon, Polynomial.coeff_monomial]; simp [e₀]
    · intro e he hne
      rw [hmon, Polynomial.coeff_monomial]
      split_ifs with he1
      · exfalso; apply hne
        have hdeg := hg (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two] at hdeg
        simp at hdeg
        ext i; fin_cases i
        · simp [e₀]; omega
        · simp [e₀, he1]
      · rfl
    · intro h; exact (h he₀).elim
  · rw [MvPolynomial.notMem_support_iff.mp he₀]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [hmon, Polynomial.coeff_monomial]
    split_ifs with he1
    · exfalso; apply he₀
      have hdeg := hg (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two] at hdeg
      simp at hdeg
      have heq : e = e₀ := by
        ext i; fin_cases i
        · simp [e₀]; omega
        · simp [e₀, he1]
      rwa [← heq]
    · rfl

/-- Embed `R₀₁[T]` (`R₀₁ = L[X₀, X₁]`) into `L[X₀, X₁, X₂, X₃]` with `T ↦ X idx`. -/
private noncomputable def polyR01ToMv4 (L : Type*) [CommRing L] (idx : Fin 4) :
    Polynomial (MvPolynomial (Fin 2) L) →+* MvPolynomial (Fin 4) L :=
  Polynomial.eval₂RingHom (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4)).toRingHom (MvPolynomial.X idx)

private lemma polyR01ToMv4_apply_sum {L : Type*} [CommRing L] (idx : Fin 4)
    (P : Polynomial (MvPolynomial (Fin 2) L)) :
    polyR01ToMv4 L idx P = ∑ k ∈ P.support, MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4) (P.coeff k) * MvPolynomial.X idx ^ k := by
  change Polynomial.eval₂ (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4)).toRingHom (MvPolynomial.X idx) P = _
  rw [Polynomial.eval₂_eq_sum]
  rfl

/-- Convert a homogeneous `H ∈ L[X₀, X₁, X₂, X₃]` (deg `m`, monic in `X₂`, no `X₃`) into a monic
polynomial `P ∈ L[X₀, X₁][T]` whose `(k)`-th coefficient is homogeneous of degree `m - k`. -/
private noncomputable def homogToPolyR01 {L : Type*} [CommRing L] (m : ℕ) (idx : Fin 4)
    (H : MvPolynomial (Fin 4) L) : Polynomial (MvPolynomial (Fin 2) L) :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.monomial k (∑ e ∈ H.support.filter (fun e => e idx = k),
      MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (H.coeff e))

private lemma homogToPolyR01_coeff {L : Type*} [CommRing L] (m : ℕ) (idx : Fin 4)
    (H : MvPolynomial (Fin 4) L) (k : ℕ) :
    (homogToPolyR01 m idx H).coeff k =
      if k ≤ m then
        ∑ e ∈ H.support.filter (fun e => e idx = k),
          MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (H.coeff e)
      else 0 := by
  rw [homogToPolyR01, poly_finset_sum_coeff]
  split_ifs with hkm
  · rw [Finset.sum_eq_single k (fun j _ hj => by rw [Polynomial.coeff_monomial, if_neg hj])
      (fun h => (h (Finset.mem_range.mpr (by omega))).elim)]
    simp
  · refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [Polynomial.coeff_monomial, if_neg (by omega)]

private lemma homogToPolyR01_coeff_hom {L : Type*} [CommRing L] {m : ℕ} {idx other : Fin 4}
    (hidx : (idx = 2 ∧ other = 3) ∨ (idx = 3 ∧ other = 2))
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous m) (hno : ∀ e ∈ H.support, e other = 0)
    (k : ℕ) :
    ((homogToPolyR01 m idx H).coeff k).IsHomogeneous (m - k) := by
  rw [homogToPolyR01_coeff]
  split_ifs with hkm
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    rw [Finset.mem_filter] at he
    have hdeg := hH (MvPolynomial.mem_support_iff.mp he.1)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
    simp at hdeg
    have hoth := hno e he.1
    apply MvPolynomial.isHomogeneous_monomial
    change ∑ i ∈ (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)).support, _ = m - k
    rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
      Fin.sum_univ_two]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · exact MvPolynomial.isHomogeneous_zero _ _ _

private lemma homogToPolyR01_monic {L : Type*} [CommRing L] [Nontrivial L] {m : ℕ} {idx other : Fin 4}
    (hidx : (idx = 2 ∧ other = 3) ∨ (idx = 3 ∧ other = 2))
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous m) (hno : ∀ e ∈ H.support, e other = 0)
    (hmonic : H.coeff (Finsupp.single idx m) = 1) :
    (homogToPolyR01 m idx H).Monic ∧ (homogToPolyR01 m idx H).natDegree = m := by
  have hcm : (homogToPolyR01 m idx H).coeff m = 1 := by
    rw [homogToPolyR01_coeff, if_pos le_rfl]
    have hmem : Finsupp.single idx m ∈ H.support.filter (fun e => e idx = m) := by
      rw [Finset.mem_filter, MvPolynomial.mem_support_iff, hmonic]
      exact ⟨one_ne_zero, by simp⟩
    rw [Finset.sum_eq_single (Finsupp.single idx m)]
    · rw [hmonic]
      have hz0 : (Finsupp.single idx m : Fin 4 →₀ ℕ) 0 = 0 := by
        rcases hidx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hz1 : (Finsupp.single idx m : Fin 4 →₀ ℕ) 1 = 0 := by
        rcases hidx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      simp [hz0, hz1, MvPolynomial.monomial_zero']
    · intro e he hne
      rw [Finset.mem_filter] at he
      exfalso; apply hne
      have hdeg := hH (MvPolynomial.mem_support_iff.mp he.1)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
      simp at hdeg
      have hoth := hno e he.1
      ext i; rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases i <;> simp <;> omega)
    · intro h; exact (h hmem).elim
  have hdeg_le : (homogToPolyR01 m idx H).natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [homogToPolyR01_coeff, if_neg (by omega)]
  have hdeg_ge : m ≤ (homogToPolyR01 m idx H).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcm]; exact one_ne_zero)
  have hdeg : (homogToPolyR01 m idx H).natDegree = m := le_antisymm hdeg_le hdeg_ge
  exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcm], hdeg⟩

private lemma polyR01ToMv4_homogToPolyR01 {L : Type*} [CommRing L] {m : ℕ} {idx other : Fin 4}
    (hidx : (idx = 2 ∧ other = 3) ∨ (idx = 3 ∧ other = 2))
    {H : MvPolynomial (Fin 4) L} (hH : H.IsHomogeneous m) (hno : ∀ e ∈ H.support, e other = 0) :
    polyR01ToMv4 L idx (homogToPolyR01 m idx H) = H := by
  classical
  rw [homogToPolyR01, map_sum]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      polyR01ToMv4 L idx (Polynomial.monomial k (∑ e ∈ H.support.filter (fun e => e idx = k),
        MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (H.coeff e))) =
      ∑ e ∈ H.support.filter (fun e => e idx = k), MvPolynomial.monomial e (H.coeff e) := by
    intro k _
    change Polynomial.eval₂ (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4)).toRingHom (MvPolynomial.X idx) (Polynomial.monomial k _) = _
    rw [Polynomial.eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mem_filter] at he
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one]
    have hoth := hno e he.1
    have hdom : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) +
        Finsupp.single idx k = e := by
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      ext i; rcases hidx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases i <;> simp [he.2, hoth])
    rw [hdom]
  rw [Finset.sum_congr rfl hterm]
  have hpart : ∑ k ∈ Finset.range (m + 1), ∑ e ∈ H.support.filter (fun e => e idx = k),
      MvPolynomial.monomial e (H.coeff e) = ∑ e ∈ H.support, MvPolynomial.monomial e (H.coeff e) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Fin 4 →₀ ℕ => e idx) (t := Finset.range (m + 1))]
    intro e he
    rw [Finset.mem_range]
    have hdeg := hH (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg
    simp at hdeg
    rcases hidx with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  rw [hpart, ← H.as_sum]

/-- Homogeneity of `X^r %ₘ P` when `P ∈ L[X₀, X₁][T]` is monic of degree `m` with `coeff k`
homogeneous of degree `m - k`. -/
private lemma modByMonic_X_pow_coeff_hom {L : Type*} [CommRing L] [Nontrivial L] {m : ℕ}
    {P : Polynomial (MvPolynomial (Fin 2) L)} (hP : P.Monic) (hdeg : P.natDegree = m)
    (hPhom : ∀ k : ℕ, (P.coeff k).IsHomogeneous (m - k)) :
    ∀ (r k : ℕ), k ≤ r → (((Polynomial.X ^ r : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P).coeff k).IsHomogeneous (r - k) := by
  intro r
  induction r with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    by_cases hm0 : m = 0
    · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP (hdeg.trans hm0)
      rw [hP1, Polynomial.modByMonic_one, Polynomial.coeff_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have h1 : (1 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P = 1 :=
        Polynomial.modByMonic_eq_self_iff hP |>.mpr (by
          rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hP.ne_zero, hdeg]
          exact_mod_cast Nat.pos_of_ne_zero hm0)
      rw [pow_zero, h1, Polynomial.coeff_one_zero]
      exact MvPolynomial.isHomogeneous_one _ _
  | succ r ih =>
    by_cases hm0 : m = 0
    · intro k _
      have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP (hdeg.trans hm0)
      rw [hP1, Polynomial.modByMonic_one, Polynomial.coeff_zero]
      exact MvPolynomial.isHomogeneous_zero _ _ _
    · have hm1 : 1 ≤ m := by omega
      let q := (Polynomial.X ^ r : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P
      let c := q.coeff (m - 1)
      have hstep : (Polynomial.X ^ (r + 1) : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P =
          Polynomial.X * q - Polynomial.C c * P := by
        have hlt_q : q.degree < P.degree := Polynomial.degree_modByMonic_lt _ hP
        have hlt_rhs : (Polynomial.X * q - Polynomial.C c * P).degree < P.degree := by
          rw [Polynomial.degree_eq_natDegree hP.ne_zero, hdeg]
          refine (Polynomial.degree_lt_iff_coeff_zero _ m).mpr fun j hj => ?_
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          cases j with
          | zero => omega
          | succ j' =>
            rw [Polynomial.coeff_X_mul]
            by_cases hjm : j' + 1 = m
            · have hj' : j' = m - 1 := by omega
              have hPm : P.coeff (j' + 1) = 1 := by rw [hjm, ← hdeg, Polynomial.coeff_natDegree, hP.leadingCoeff]
              rw [hPm, hj', mul_one, sub_self]
            · have hq0 : q.coeff j' = 0 := by
                have hle : q.degree < m := by rwa [Polynomial.degree_eq_natDegree hP.ne_zero, hdeg] at hlt_q
                exact (Polynomial.degree_lt_iff_coeff_zero q m).mp hle j' (by omega)
              have hP0 : P.coeff (j' + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [hq0, hP0]
        have hdiff : Polynomial.X ^ (r + 1) - (Polynomial.X * q - Polynomial.C c * P) =
            P * (Polynomial.X * (Polynomial.X ^ r /ₘ P) + Polynomial.C c) := by
          have hdiv := (Polynomial.modByMonic_add_div (Polynomial.X ^ r) P).symm
          calc Polynomial.X ^ (r + 1) - (Polynomial.X * q - Polynomial.C c * P)
              = Polynomial.X * (q + P * (Polynomial.X ^ r /ₘ P)) - (Polynomial.X * q - Polynomial.C c * P) := by
                  rw [pow_succ', ← hdiv]
            _ = P * (Polynomial.X * (Polynomial.X ^ r /ₘ P) + Polynomial.C c) := by ring
        rw [← Polynomial.modByMonic_eq_self_iff hP] at hlt_rhs
        rw [← hlt_rhs]
        have hmod : (Polynomial.X ^ (r + 1) : Polynomial (MvPolynomial (Fin 2) L)) =
            (Polynomial.X * q - Polynomial.C c * P) + P * (Polynomial.X * (Polynomial.X ^ r /ₘ P) + Polynomial.C c) := by
          linear_combination hdiff
        conv_lhs => rw [hmod]
        have hmul0 : (P * (Polynomial.X * (Polynomial.X ^ r /ₘ P) + Polynomial.C c)) %ₘ P = 0 :=
          (Polynomial.modByMonic_eq_zero_iff_dvd hP).mpr (dvd_mul_right P _)
        rw [Polynomial.add_modByMonic, hmul0, add_zero]
      intro k hk
      rw [hstep, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      refine MvPolynomial.IsHomogeneous.sub ?_ ?_
      · cases k with
        | zero => rw [Polynomial.coeff_X_mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        | succ k' =>
          rw [Polynomial.coeff_X_mul]
          have hk1 : k' ≤ r := by omega
          have heq : r - k' = r + 1 - (k' + 1) := by omega
          rw [← heq]
          exact ih k' hk1
      · by_cases hmr : m - 1 ≤ r
        · by_cases hkm : k ≤ m
          · have hc_hom : c.IsHomogeneous (r - (m - 1)) := ih (m - 1) hmr
            have heq : r - (m - 1) + (m - k) = r + 1 - k := by omega
            rw [← heq]
            exact hc_hom.mul (hPhom k)
          · have hP0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hP0, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
        · have hc0 : c = 0 := by
            have hq_eq : q = Polynomial.X ^ r := (Polynomial.modByMonic_eq_self_iff hP).mpr (by
              rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP.ne_zero, hdeg]
              exact_mod_cast (show r < m by omega))
            simp [c, hq_eq, Polynomial.coeff_X_pow, show m - 1 ≠ r by omega]
          rw [hc0, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _

/-- 4×4 determinant invariance when adding `R`-linear combinations of rows `0, 1` to rows `2, 3`. -/
private lemma det4_add_rows_23 {R : Type*} [CommRing R]
    (a00 a01 a02 a03 a10 a11 a12 a13 b20 b21 b30 b31 c20 c21 c30 c31 : R) :
    (Matrix.of ![![a00, a01, a02, a03],
       ![a10, a11, a12, a13],
       ![b20 + c20 * a00 + c21 * a10, b21 + c20 * a01 + c21 * a11, c20 * a02 + c21 * a12, c20 * a03 + c21 * a13],
       ![b30 + c30 * a00 + c31 * a10, b31 + c30 * a01 + c31 * a11, c30 * a02 + c31 * a12, c30 * a03 + c31 * a13]]).det =
    (a02 * a13 - a03 * a12) * (b20 * b31 - b21 * b30) := by
  rw [det_fin_four_expand]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue]
  ring

private lemma span_X01_pow_le_span_pow_pair {L : Type*} [CommRing L] (N d : ℕ) (hN : 2 * d - 1 ≤ N) :
    (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) L))) ^ N ≤
      Ideal.span ({MvPolynomial.X 0 ^ d, MvPolynomial.X 1 ^ d} : Set (MvPolynomial (Fin 2) L)) := by
  have hpow_le : ∀ n : ℕ, (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) L))) ^ n ≤
      Ideal.span { p : MvPolynomial (Fin 2) L | ∃ a b : ℕ, a + b = n ∧ p = MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b } := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span ⟨0, 0, rfl, by simp⟩
    | succ n ih =>
      rw [pow_succ, Ideal.mul_le]
      intro x hx y hy
      have hx' := ih hx
      rw [Ideal.mem_span_pair] at hy
      obtain ⟨u, v, rfl⟩ := hy
      refine Submodule.span_induction ?_ (by simp)
        (fun r₁ r₂ _ _ hr₁ hr₂ => by rw [add_mul]; exact Ideal.add_mem _ hr₁ hr₂)
        (fun r s _ hs => by
          change (r * s) * (u * MvPolynomial.X 0 + v * MvPolynomial.X 1) ∈ _
          rw [mul_assoc]; exact Ideal.mul_mem_left _ r hs) hx'
      rintro _ ⟨a, b, hab, rfl⟩
      have h1 : (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b) * (u * MvPolynomial.X 0 + v * MvPolynomial.X 1) =
          u * (MvPolynomial.X 0 ^ (a + 1) * MvPolynomial.X 1 ^ b) +
          v * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b + 1)) := by
        rw [pow_succ, pow_succ]; ring
      rw [h1]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ u (Ideal.subset_span ⟨a + 1, b, by omega, rfl⟩))
        (Ideal.mul_mem_left _ v (Ideal.subset_span ⟨a, b + 1, by omega, rfl⟩))
  refine (hpow_le N).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨a, b, hab, rfl⟩
  by_cases ha : d ≤ a
  · have hsp : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ a * MvPolynomial.X 1 ^ b =
        (MvPolynomial.X 0 ^ (a - d) * MvPolynomial.X 1 ^ b) * MvPolynomial.X 0 ^ d := by
      conv_lhs => rw [show a = (a - d) + d by omega, pow_add]
      ring
    rw [hsp]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · have hb : d ≤ b := by omega
    have hsp : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) L) ^ a * MvPolynomial.X 1 ^ b =
        (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ (b - d)) * MvPolynomial.X 1 ^ d := by
      conv_lhs => rw [show b = (b - d) + d by omega, pow_add]
      ring
    rw [hsp]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))

private lemma upperTriangular_pow_mem_J01 {L : Type*} [CommRing L] {m : ℕ}
    {P : Polynomial (MvPolynomial (Fin 2) L)} (hPm : P.Monic) (hPd : P.natDegree = m)
    (hPh : ∀ k, (P.coeff k).IsHomogeneous (m - k)) (K_pow d_pow : ℕ) (hKd : 2 * d_pow - 1 ≤ K_pow) (r : ℕ) :
    (((Polynomial.X ^ m - P) ^ K_pow).coeff r) ∈
      Ideal.span ({MvPolynomial.X 0 ^ d_pow, MvPolynomial.X 1 ^ d_pow} : Set (MvPolynomial (Fin 2) L)) := by
  have hcoeff_I : ∀ k : ℕ, ((Polynomial.X ^ m - P).coeff k) ∈
      Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) L)) := by
    intro k
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    by_cases hkm : k = m
    · subst hkm
      rw [if_pos rfl, ← hPd, Polynomial.coeff_natDegree, hPm.leadingCoeff, sub_self]
      exact Ideal.zero_mem _
    · rw [if_neg hkm, zero_sub]
      apply Submodule.neg_mem
      by_cases hlt : k < m
      · have hpk := hPh k
        rw [(P.coeff k).as_sum]
        refine Ideal.sum_mem _ fun e he => ?_
        have hdeg := hpk (MvPolynomial.mem_support_iff.mp he)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_two] at hdeg
        simp at hdeg
        by_cases he0 : e 0 = 0
        · have he1 : 1 ≤ e 1 := by omega
          have hsp : MvPolynomial.monomial e ((P.coeff k).coeff e) =
              MvPolynomial.monomial (e - Finsupp.single 1 1) ((P.coeff k).coeff e) * MvPolynomial.X 1 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
            have hmeq : e = e - Finsupp.single 1 1 + Finsupp.single 1 1 := by
              ext i; fin_cases i <;> simp; omega
            rw [← hmeq]
          rw [hsp]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
        · have hsp : MvPolynomial.monomial e ((P.coeff k).coeff e) =
              MvPolynomial.monomial (e - Finsupp.single 0 1) ((P.coeff k).coeff e) * MvPolynomial.X 0 := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
            have hmeq : e = e - Finsupp.single 0 1 + Finsupp.single 0 1 := by
              ext i; fin_cases i <;> simp; omega
            rw [← hmeq]
          rw [hsp]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
      · have h0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0]; exact Ideal.zero_mem _
  have hpow_I : ∀ n : ℕ, ∀ s : ℕ, (((Polynomial.X ^ m - P) ^ n).coeff s) ∈
      (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set (MvPolynomial (Fin 2) L))) ^ n := by
    intro n
    induction n with
    | zero => intro s; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      intro s
      rw [pow_succ, pow_succ, Polynomial.coeff_mul]
      refine Ideal.sum_mem _ fun ij _ => Ideal.mul_mem_mul (ih ij.1) (hcoeff_I ij.2)
  exact span_X01_pow_le_span_pow_pair K_pow d_pow hKd (hpow_I K_pow r)

private lemma upperTriangular_algRes_eq_targetExp
    {L : Type*} [Field L]
    {f : Fin 4 → MvPolynomial (Fin 4) L}
    (d_pow K_pow : ℕ) (hd_pos : 1 ≤ d_pow) (hKd : 2 * d_pow - 1 ≤ K_pow)
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) L))
    (hA_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) L) ^ d_pow = ∑ j : Fin 4, A i j * f j)
    {m : ℕ} (hm : 3 ≤ m)
    {H₂ H₃ B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) L}
    (hH₂_hom : H₂.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0)
    (hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1)
    (hH₂_eq : H₂ = B₂₀ * f 0 + B₂₁ * f 1)
    (hH₃_hom : H₃.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃.support, e 2 = 0)
    (hH₃_monic : H₃.coeff (Finsupp.single 3 m) = 1)
    (hH₃_eq : H₃ = B₃₀ * f 0 + B₃₁ * f 1)
    (testNum : MvPolynomial (Fin 4) L) :
    let Q₂_hom := polyR01ToMv4 L 2 (powQuot (homogToPolyR01 m 2 H₂) m K_pow)
    let Q₃_hom := polyR01ToMv4 L 3 (powQuot (homogToPolyR01 m 3 H₃) m K_pow)
    let Φ := (B₂₀ * B₃₁ - B₂₁ * B₃₀) * (A 0 2 * A 1 3 - A 0 3 * A 1 2) * testNum
    let targetExp : Fin 4 →₀ ℕ :=
      Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1) +
        Finsupp.single 2 (K_pow * m - 1) + Finsupp.single 3 (K_pow * m - 1)
    algRes d_pow A testNum = (Q₂_hom * Q₃_hom * Φ).coeff targetExp := by
  classical
  intro Q₂_hom Q₃_hom Φ targetExp
  have ⟨hP₂_monic, hP₂_deg⟩ := homogToPolyR01_monic (Or.inl ⟨rfl, rfl⟩) hH₂_hom hH₂_no3 hH₂_monic
  have ⟨hP₃_monic, hP₃_deg⟩ := homogToPolyR01_monic (Or.inr ⟨rfl, rfl⟩) hH₃_hom hH₃_no2 hH₃_monic
  have hP₂_hom := homogToPolyR01_coeff_hom (Or.inl ⟨rfl, rfl⟩) hH₂_hom hH₂_no3
  have hP₃_hom := homogToPolyR01_coeff_hom (Or.inr ⟨rfl, rfl⟩) hH₃_hom hH₃_no2
  have hpowK_2 := upperTriangular_pow_mem_J01 hP₂_monic hP₂_deg hP₂_hom K_pow d_pow hKd
  have hpowK_3 := upperTriangular_pow_mem_J01 hP₃_monic hP₃_deg hP₃_hom K_pow d_pow hKd
  have hR_in_Xd : ∀ (idx : Fin 4) (R : Polynomial (MvPolynomial (Fin 2) L)),
      (∀ r, R.coeff r ∈ Ideal.span ({MvPolynomial.X 0 ^ d_pow, MvPolynomial.X 1 ^ d_pow} : Set (MvPolynomial (Fin 2) L))) →
      ∃ C₀ C₁ : MvPolynomial (Fin 4) L,
        polyR01ToMv4 L idx R = C₀ * MvPolynomial.X 0 ^ d_pow + C₁ * MvPolynomial.X 1 ^ d_pow := by
    intro idx R hR
    have hmem : polyR01ToMv4 L idx R ∈
        Ideal.span ({MvPolynomial.X 0 ^ d_pow, MvPolynomial.X 1 ^ d_pow} : Set (MvPolynomial (Fin 4) L)) := by
      rw [polyR01ToMv4_apply_sum]
      refine Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ ?_
      have hk := hR k
      rw [Ideal.mem_span_pair] at hk
      obtain ⟨u, v, huv⟩ := hk
      rw [← huv, map_add, map_mul, map_mul, map_pow, map_pow, MvPolynomial.rename_X, MvPolynomial.rename_X]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
    obtain ⟨C₀, C₁, hC⟩ := Ideal.mem_span_pair.mp hmem
    exact ⟨C₀, C₁, hC.symm⟩
  obtain ⟨C₂₀, C₂₁, hC₂⟩ := hR_in_Xd 2 ((Polynomial.X ^ m - homogToPolyR01 m 2 H₂) ^ K_pow) hpowK_2
  obtain ⟨C₃₀, C₃₁, hC₃⟩ := hR_in_Xd 3 ((Polynomial.X ^ m - homogToPolyR01 m 3 H₃) ^ K_pow) hpowK_3
  have hK_pos : 1 ≤ K_pow := by omega
  have hX2_Km : (MvPolynomial.X 2 : MvPolynomial (Fin 4) L) ^ (K_pow * m) =
      Q₂_hom * H₂ + C₂₀ * MvPolynomial.X 0 ^ d_pow + C₂₁ * MvPolynomial.X 1 ^ d_pow := by
    have h1 := congrArg (polyR01ToMv4 L 2) (mul_powQuot_eq (homogToPolyR01 m 2 H₂) m K_pow hK_pos)
    have hX2_ev : polyR01ToMv4 L 2 Polynomial.X = MvPolynomial.X 2 := by
      change Polynomial.eval₂ _ _ Polynomial.X = _; exact Polynomial.eval₂_X _ _
    rw [map_mul, map_sub, map_pow, hX2_ev, polyR01ToMv4_homogToPolyR01 (Or.inl ⟨rfl, rfl⟩) hH₂_hom hH₂_no3, hC₂] at h1
    rw [show m * K_pow = K_pow * m by ring] at h1
    linear_combination -h1
  have hX3_Km : (MvPolynomial.X 3 : MvPolynomial (Fin 4) L) ^ (K_pow * m) =
      Q₃_hom * H₃ + C₃₀ * MvPolynomial.X 0 ^ d_pow + C₃₁ * MvPolynomial.X 1 ^ d_pow := by
    have h1 := congrArg (polyR01ToMv4 L 3) (mul_powQuot_eq (homogToPolyR01 m 3 H₃) m K_pow hK_pos)
    have hX3_ev : polyR01ToMv4 L 3 Polynomial.X = MvPolynomial.X 3 := by
      change Polynomial.eval₂ _ _ Polynomial.X = _; exact Polynomial.eval₂_X _ _
    rw [map_mul, map_sub, map_pow, hX3_ev, polyR01ToMv4_homogToPolyR01 (Or.inr ⟨rfl, rfl⟩) hH₃_hom hH₃_no2, hC₃] at h1
    rw [show m * K_pow = K_pow * m by ring] at h1
    linear_combination -h1
  let U' : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) L) :=
    Matrix.of ![![A 0 0, A 0 1, A 0 2, A 0 3],
      ![A 1 0, A 1 1, A 1 2, A 1 3],
      ![Q₂_hom * B₂₀ + C₂₀ * A 0 0 + C₂₁ * A 1 0, Q₂_hom * B₂₁ + C₂₀ * A 0 1 + C₂₁ * A 1 1,
        C₂₀ * A 0 2 + C₂₁ * A 1 2, C₂₀ * A 0 3 + C₂₁ * A 1 3],
      ![Q₃_hom * B₃₀ + C₃₀ * A 0 0 + C₃₁ * A 1 0, Q₃_hom * B₃₁ + C₃₀ * A 0 1 + C₃₁ * A 1 1,
        C₃₀ * A 0 2 + C₃₁ * A 1 2, C₃₀ * A 0 3 + C₃₁ * A 1 3]]
  let p' : Fin 4 → Polynomial L := ![Polynomial.X ^ d_pow, Polynomial.X ^ d_pow, Polynomial.X ^ (K_pow * m), Polynomial.X ^ (K_pow * m)]
  have hU'_eq : ∀ i : Fin 4, Polynomial.aeval (MvPolynomial.X i) (p' i) = ∑ j : Fin 4, U' i j * f j := by
    rw [forall_fin_four]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p', U', Fin.sum_univ_four] using hA_eq 0
    · simpa [p', U', Fin.sum_univ_four] using hA_eq 1
    · change Polynomial.aeval (MvPolynomial.X 2) (Polynomial.X ^ (K_pow * m)) = ∑ j : Fin 4, U' 2 j * f j
      rw [map_pow, Polynomial.aeval_X]
      have h0 := hA_eq 0; have h1 := hA_eq 1
      rw [Fin.sum_univ_four] at h0 h1 ⊢
      simp only [U', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hX2_Km, hH₂_eq, h0, h1]; ring
    · change Polynomial.aeval (MvPolynomial.X 3) (Polynomial.X ^ (K_pow * m)) = ∑ j : Fin 4, U' 3 j * f j
      rw [map_pow, Polynomial.aeval_X]
      have h0 := hA_eq 0; have h1 := hA_eq 1
      rw [Fin.sum_univ_four] at h0 h1 ⊢
      simp only [U', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hX3_Km, hH₃_eq, h0, h1]; ring
  have hU'_det : U'.det = Q₂_hom * Q₃_hom * ((B₂₀ * B₃₁ - B₂₁ * B₃₀) * (A 0 2 * A 1 3 - A 0 3 * A 1 2)) := by
    dsimp only [U']
    rw [det4_add_rows_23]; ring
  have htest_det : testNum * U'.det = Q₂_hom * Q₃_hom * Φ := by
    rw [hU'_det]; dsimp only [Φ]; ring
  rw [algRes_eq_schejaStorchEta hd_pos A hA_eq testNum]
  have hp'_monic : ∀ i : Fin 4, (p' i).Monic := by
    rw [forall_fin_four]
    exact ⟨Polynomial.monic_X_pow _, Polynomial.monic_X_pow _, Polynomial.monic_X_pow _, Polynomial.monic_X_pow _⟩
  have hKm_pos : 1 ≤ K_pow * m := Nat.mul_pos hK_pos (by omega)
  have hp'_pos : ∀ i : Fin 4, 0 < (p' i).natDegree := by
    rw [forall_fin_four]
    refine ⟨?_, ?_, ?_, ?_⟩
    · change 0 < (Polynomial.X ^ d_pow : Polynomial L).natDegree; rw [Polynomial.natDegree_X_pow]; omega
    · change 0 < (Polynomial.X ^ d_pow : Polynomial L).natDegree; rw [Polynomial.natDegree_X_pow]; omega
    · change 0 < (Polynomial.X ^ (K_pow * m) : Polynomial L).natDegree; rw [Polynomial.natDegree_X_pow]; omega
    · change 0 < (Polynomial.X ^ (K_pow * m) : Polynomial L).natDegree; rw [Polynomial.natDegree_X_pow]; omega
  have hind := schejaStorchEta_indep
    (f := f) (p := fun _ : Fin 4 => (Polynomial.X ^ d_pow : Polynomial L))
    (fun _ => Polynomial.monic_X_pow d_pow) (fun _ => by rw [Polynomial.natDegree_X_pow]; omega)
    A (fun i => by simp only [map_pow, Polynomial.aeval_X]; exact hA_eq i)
    (p' := p') hp'_monic hp'_pos U' hU'_eq
  rw [← hind, schejaStorchEta_mk, htest_det]
  have huni_pow : ∀ (N k : ℕ), 1 ≤ N → uniMu (Polynomial.X ^ N : Polynomial L) (Polynomial.X ^ k) =
      if k = N - 1 then 1 else 0 := by
    intro N k hN
    change ((Polynomial.X ^ k : Polynomial L) %ₘ (Polynomial.X ^ N)).coeff ((Polynomial.X ^ N : Polynomial L).natDegree - 1) = _
    rw [Polynomial.natDegree_X_pow]
    by_cases hlt : k < N
    · rw [(Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X_pow N)).mpr (by
        rw [Polynomial.degree_X_pow, Polynomial.degree_X_pow]; exact_mod_cast hlt),
        Polynomial.coeff_X_pow]
      by_cases h : k = N - 1
      · simp [h]
      · simp [h, Ne.symm h]
    · have hdiv : (Polynomial.X ^ N : Polynomial L) ∣ Polynomial.X ^ k := pow_dvd_pow _ (by omega)
      have hmod0 : (Polynomial.X ^ k : Polynomial L) %ₘ (Polynomial.X ^ N) = 0 :=
        (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow N)).mpr hdiv
      rw [hmod0, Polynomial.coeff_zero, if_neg (by omega)]
  change ∑ e ∈ (Q₂_hom * Q₃_hom * Φ).support, (Q₂_hom * Q₃_hom * Φ).coeff e *
      ∏ i : Fin 4, uniMu (p' i) (Polynomial.X ^ e i) = _
  have hprod_eq : ∀ e : Fin 4 →₀ ℕ,
      (∏ i : Fin 4, uniMu (p' i) (Polynomial.X ^ e i)) = if e = targetExp then 1 else 0 := by
    intro e
    rw [Fin.prod_univ_four]
    simp only [p', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, huni_pow d_pow _ hd_pos, huni_pow (K_pow * m) _ hKm_pos]
    by_cases he : e = targetExp
    · subst he
      simp [targetExp]
    · rw [if_neg he]
      have hne : e 0 ≠ d_pow - 1 ∨ e 1 ≠ d_pow - 1 ∨ e 2 ≠ K_pow * m - 1 ∨ e 3 ≠ K_pow * m - 1 := by
        by_contra hall; push Not at hall
        apply he; ext i; fin_cases i <;> simp [targetExp, hall]
      rcases hne with h | h | h | h <;> simp [h]
  simp_rw [hprod_eq]
  by_cases ht : targetExp ∈ (Q₂_hom * Q₃_hom * Φ).support
  · rw [Finset.sum_eq_single targetExp]
    · simp
    · intro e _ hne; simp [hne]
    · intro h; exact (h ht).elim
  · rw [Finset.sum_eq_zero (fun e he => by simp [show e ≠ targetExp from fun h => ht (h ▸ he)]),
      MvPolynomial.notMem_support_iff.mp ht]

private lemma upperTriangular_g_pq_coeff_eq {L : Type*} [CommRing L] (d_pow K_pow m : ℕ)
    (Q₂_poly Q₃_poly : Polynomial (MvPolynomial (Fin 2) L)) (Φ : MvPolynomial (Fin 4) L) :
    let targetExp : Fin 4 →₀ ℕ :=
      Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1) +
        Finsupp.single 2 (K_pow * m - 1) + Finsupp.single 3 (K_pow * m - 1)
    (∑ e ∈ Φ.support,
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)) (Φ.coeff e) *
        ((Polynomial.X ^ e 2 * Q₂_poly).coeff (K_pow * m - 1)) *
        ((Polynomial.X ^ e 3 * Q₃_poly).coeff (K_pow * m - 1))).coeff
        (Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) =
      (polyR01ToMv4 L 2 Q₂_poly * polyR01ToMv4 L 3 Q₃_poly * Φ).coeff targetExp := by
  classical
  intro targetExp
  let R₀₁ := MvPolynomial (Fin 2) L
  let Q₂_hom := polyR01ToMv4 L 2 Q₂_poly
  let Q₃_hom := polyR01ToMv4 L 3 Q₃_poly
  have hren_mul : ∀ (p : R₀₁) (k₂ k₃ : ℕ),
      (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4) p * MvPolynomial.X 2 ^ k₂ * MvPolynomial.X 3 ^ k₃).coeff targetExp =
        if k₂ = K_pow * m - 1 ∧ k₃ = K_pow * m - 1 then p.coeff (Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) else 0 := by
    intro p k₂ k₃
    conv_lhs => rw [p.as_sum, map_sum, Finset.sum_mul, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hterm : ∀ d ∈ p.support,
        (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4) (MvPolynomial.monomial d (p.coeff d)) * MvPolynomial.X 2 ^ k₂ *
          MvPolynomial.X 3 ^ k₃).coeff targetExp =
        if d = Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1) ∧ k₂ = K_pow * m - 1 ∧ k₃ = K_pow * m - 1 then p.coeff d else 0 := by
      intro d _
      rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one, MvPolynomial.coeff_monomial]
      have hiff : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) d + Finsupp.single 2 k₂ + Finsupp.single 3 k₃ = targetExp ↔
          d = Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1) ∧ k₂ = K_pow * m - 1 ∧ k₃ = K_pow * m - 1 := by
        constructor
        · intro h
          have h0 := congrArg (fun x : Fin 4 →₀ ℕ => x 0) h
          have h1 := congrArg (fun x : Fin 4 →₀ ℕ => x 1) h
          have h2 := congrArg (fun x : Fin 4 →₀ ℕ => x 2) h
          have h3 := congrArg (fun x : Fin 4 →₀ ℕ => x 3) h
          have hinj : Function.Injective (![0, 1] : Fin 2 → Fin 4) := by
            intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
          have hm0 : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) d 0 = d 0 := by
            have := Finsupp.mapDomain_apply hinj d (0 : Fin 2)
            simpa using this
          have hm1 : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) d 1 = d 1 := by
            have := Finsupp.mapDomain_apply hinj d (1 : Fin 2)
            simpa using this
          have hm2 : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) d 2 = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
          have hm3 : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) d 3 = 0 := by
            rw [Finsupp.mapDomain_of_notMem_range]; rintro ⟨i, hi⟩; fin_cases i <;> simp at hi
          simp only [Finsupp.add_apply, hm0, hm1, hm2, hm3, targetExp, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
            Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
            Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2),
            add_zero, zero_add] at h0 h1 h2 h3
          refine ⟨by ext i; fin_cases i <;> simp [h0, h1], h2, h3⟩
        · rintro ⟨rfl, rfl, rfl⟩
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
          rfl
      by_cases h1 : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) d + Finsupp.single 2 k₂ + Finsupp.single 3 k₃ = targetExp
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]
    rw [Finset.sum_congr rfl hterm]
    split_ifs with hk
    · by_cases hmem : Finsupp.single (0 : Fin 2) (d_pow - 1) + Finsupp.single 1 (d_pow - 1) ∈ p.support
      · rw [Finset.sum_eq_single (Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1))]
        · simp [hk]
        · intro d _ hne; simp only [hne, false_and, ↓reduceIte]
        · intro h; exact (h hmem).elim
      · rw [Finset.sum_eq_zero (fun d hd => by
            have hne : d ≠ Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1) := fun h => hmem (h ▸ hd)
            simp only [hne, false_and, ↓reduceIte]),
          MvPolynomial.notMem_support_iff.mp hmem]
    · refine Finset.sum_eq_zero fun d _ => ?_
      simp [hk]
  have hmon_coeff : ∀ (e : Fin 4 →₀ ℕ) (c : L),
      (Q₂_hom * Q₃_hom * MvPolynomial.monomial e c).coeff targetExp =
        (MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) c *
          ((Polynomial.X ^ e 2 * Q₂_poly).coeff (K_pow * m - 1)) *
          ((Polynomial.X ^ e 3 * Q₃_poly).coeff (K_pow * m - 1))).coeff
          (Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) := by
    intro e c
    have hsplit_e : MvPolynomial.monomial e c =
        MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4) (MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) c) *
          MvPolynomial.X 2 ^ e 2 * MvPolynomial.X 3 ^ e 3 := by
      rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, mul_one, mul_one]
      have he_eq : Finsupp.mapDomain (![0, 1] : Fin 2 → Fin 4) (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) +
          Finsupp.single 2 (e 2) + Finsupp.single 3 (e 3) = e := by
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
        ext i; fin_cases i <;> simp
      rw [he_eq]
    have hexp : Q₂_hom * Q₃_hom * MvPolynomial.monomial e c =
        ∑ k₂ ∈ Q₂_poly.support, ∑ k₃ ∈ Q₃_poly.support,
          MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4)
            (MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) c *
              Q₂_poly.coeff k₂ * Q₃_poly.coeff k₃) *
            MvPolynomial.X 2 ^ (e 2 + k₂) * MvPolynomial.X 3 ^ (e 3 + k₃) := by
      rw [hsplit_e, show Q₂_hom = polyR01ToMv4 L 2 Q₂_poly from rfl,
        show Q₃_hom = polyR01ToMv4 L 3 Q₃_poly from rfl,
        polyR01ToMv4_apply_sum, polyR01ToMv4_apply_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₃ _ => ?_
      rw [map_mul, map_mul, pow_add, pow_add]
      ring
    rw [hexp, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum, hren_mul]
    rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul']
    split_ifs with h2 h3
    · by_cases hk2 : K_pow * m - 1 - e 2 ∈ Q₂_poly.support
      · rw [Finset.sum_eq_single (K_pow * m - 1 - e 2)]
        · by_cases hk3 : K_pow * m - 1 - e 3 ∈ Q₃_poly.support
          · rw [Finset.sum_eq_single (K_pow * m - 1 - e 3)]
            · simp [show e 2 + (K_pow * m - 1 - e 2) = K_pow * m - 1 by omega,
                show e 3 + (K_pow * m - 1 - e 3) = K_pow * m - 1 by omega]
            · intro k₃ _ hne; simp [show e 3 + k₃ ≠ K_pow * m - 1 by omega]
            · intro h; exact (h hk3).elim
          · rw [Polynomial.notMem_support_iff.mp hk3, mul_zero]
            simp only [MvPolynomial.coeff_zero]
            refine Finset.sum_eq_zero fun k₃ hk3' => ?_
            have hne : k₃ ≠ K_pow * m - 1 - e 3 := fun h => hk3 (h ▸ hk3')
            simp [show e 3 + k₃ ≠ K_pow * m - 1 by omega]
        · intro k₂ _ hne; refine Finset.sum_eq_zero fun k₃ _ => ?_
          simp [show e 2 + k₂ ≠ K_pow * m - 1 by omega]
        · intro h; exact (h hk2).elim
      · rw [Polynomial.notMem_support_iff.mp hk2, mul_zero, zero_mul]
        simp only [MvPolynomial.coeff_zero]
        refine Finset.sum_eq_zero fun k₂ hk2' => Finset.sum_eq_zero fun k₃ _ => ?_
        have hne : k₂ ≠ K_pow * m - 1 - e 2 := fun h => hk2 (h ▸ hk2')
        simp [show e 2 + k₂ ≠ K_pow * m - 1 by omega]
    · simp only [mul_zero]
      refine Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun k₃ _ => ?_
      simp [show e 3 + k₃ ≠ K_pow * m - 1 by omega]
    · simp only [mul_zero]
      refine Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun k₃ _ => ?_
      simp [show e 2 + k₂ ≠ K_pow * m - 1 by omega]
    · simp only [mul_zero]
      refine Finset.sum_eq_zero fun k₂ _ => Finset.sum_eq_zero fun k₃ _ => ?_
      simp [show e 2 + k₂ ≠ K_pow * m - 1 by omega]
  conv_rhs => rw [Φ.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun e _ => (hmon_coeff e (Φ.coeff e)).symm

private lemma upperTriangular_eval_g01_eq_mvMu
    {L F : Type*} [Field L] [Field F] [Algebra L F] [Algebra (Polynomial L) F]
    [IsScalarTower L (Polynomial L) F]
    {m : ℕ} {H₂ H₃ Φ : MvPolynomial (Fin 4) L}
    (hH₂_hom : H₂.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0)
    (hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1)
    (hH₃_hom : H₃.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃.support, e 2 = 0)
    (hH₃_monic : H₃.coeff (Finsupp.single 3 m) = 1) :
    let z : F := algebraMap (Polynomial L) F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0] H₂
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X] H₃
    let P₂ := homogToPolyR01 m 2 H₂
    let P₃ := homogToPolyR01 m 3 H₃
    let g₀₁ : MvPolynomial (Fin 2) L := ∑ e ∈ Φ.support,
      MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (Φ.coeff e) *
        (((Polynomial.X ^ e 2 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P₂).coeff (m - 1)) *
        (((Polynomial.X ^ e 3 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P₃).coeff (m - 1))
    algebraMap (Polynomial L) F (eval01ToPoly L g₀₁) = mvMu ![p₂F, p₃F] (dehomF Φ) := by
  classical
  intro z dehomF p₂F p₃F P₂ P₃ g₀₁
  let R₀₁ := MvPolynomial (Fin 2) L
  have ⟨hP₂_monic, hP₂_deg⟩ := homogToPolyR01_monic (Or.inl ⟨rfl, rfl⟩) hH₂_hom hH₂_no3 hH₂_monic
  have ⟨hP₃_monic, hP₃_deg⟩ := homogToPolyR01_monic (Or.inr ⟨rfl, rfl⟩) hH₃_hom hH₃_no2 hH₃_monic
  let evF : R₀₁ →+* F := (algebraMap (Polynomial L) F).comp (eval01ToPoly L)
  have hevF_C : ∀ c : L, evF (MvPolynomial.C c) = algebraMap L F c := fun c => by
    change algebraMap (Polynomial L) F (MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] (MvPolynomial.C c)) = _
    rw [MvPolynomial.eval₂Hom_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply L (Polynomial L) F]
  have hevF_X0 : evF (MvPolynomial.X 0) = 1 := by
    change algebraMap (Polynomial L) F (MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] (MvPolynomial.X 0)) = 1
    rw [MvPolynomial.eval₂Hom_X']; exact map_one _
  have hevF_X1 : evF (MvPolynomial.X 1) = z := by
    change algebraMap (Polynomial L) F (MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X] (MvPolynomial.X 1)) = z
    rw [MvPolynomial.eval₂Hom_X']; rfl
  have hpolyR01_C : ∀ (idx : Fin 4) (r : R₀₁), polyR01ToMv4 L idx (Polynomial.C r) =
      MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4) r := fun idx r => by
    change Polynomial.eval₂ _ _ (Polynomial.C r) = _; exact Polynomial.eval₂_C _ _
  have hpolyR01_X : ∀ (idx : Fin 4), polyR01ToMv4 L idx Polynomial.X = MvPolynomial.X idx := fun idx => by
    change Polynomial.eval₂ _ _ Polynomial.X = _; exact Polynomial.eval₂_X _ _
  have hp₂F_eq : P₂.map evF = p₂F := by
    have h1 : Polynomial.eval₂ (Polynomial.C.comp evF) Polynomial.X P₂ = P₂.map evF := rfl
    rw [← h1]
    have hcomp : Polynomial.eval₂RingHom (Polynomial.C.comp evF) Polynomial.X =
        (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0]).comp
          (polyR01ToMv4 L 2) := by
      apply Polynomial.ringHom_ext
      · intro r
        change Polynomial.eval₂ (Polynomial.C.comp evF) Polynomial.X (Polynomial.C r) =
          MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0]
            (polyR01ToMv4 L 2 (Polynomial.C r))
        rw [Polynomial.eval₂_C, RingHom.comp_apply, hpolyR01_C]
        induction r using MvPolynomial.induction_on with
        | C c => rw [hevF_C, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
        | mul_X u i hu =>
          rw [map_mul, map_mul, map_mul, map_mul, hu]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [hevF_X0, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']; exact map_one _
          · have hj : j = 0 := Subsingleton.elim j 0; subst hj
            change Polynomial.C (evF (MvPolynomial.X 1)) =
              MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0]
                (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4) (MvPolynomial.X 1))
            rw [hevF_X1, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']; rfl
      · change Polynomial.eval₂ _ _ Polynomial.X = MvPolynomial.eval₂Hom _ _ (polyR01ToMv4 L 2 Polynomial.X)
        rw [Polynomial.eval₂_X, hpolyR01_X, MvPolynomial.eval₂Hom_X']; rfl
    have h2 := RingHom.congr_fun hcomp P₂
    change Polynomial.eval₂ (Polynomial.C.comp evF) Polynomial.X P₂ =
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0]
        (polyR01ToMv4 L 2 P₂) at h2
    rw [h2, polyR01ToMv4_homogToPolyR01 (Or.inl ⟨rfl, rfl⟩) hH₂_hom hH₂_no3]
  have hp₃F_eq : P₃.map evF = p₃F := by
    have h1 : Polynomial.eval₂ (Polynomial.C.comp evF) Polynomial.X P₃ = P₃.map evF := rfl
    rw [← h1]
    have hcomp : Polynomial.eval₂RingHom (Polynomial.C.comp evF) Polynomial.X =
        (MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X]).comp
          (polyR01ToMv4 L 3) := by
      apply Polynomial.ringHom_ext
      · intro r
        change Polynomial.eval₂ (Polynomial.C.comp evF) Polynomial.X (Polynomial.C r) =
          MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X]
            (polyR01ToMv4 L 3 (Polynomial.C r))
        rw [Polynomial.eval₂_C, RingHom.comp_apply, hpolyR01_C]
        induction r using MvPolynomial.induction_on with
        | C c => rw [hevF_C, MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
        | mul_X u i hu =>
          rw [map_mul, map_mul, map_mul, map_mul, hu]
          congr 1
          refine Fin.cases ?_ (fun j => ?_) i
          · rw [hevF_X0, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']; exact map_one _
          · have hj : j = 0 := Subsingleton.elim j 0; subst hj
            change Polynomial.C (evF (MvPolynomial.X 1)) =
              MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X]
                (MvPolynomial.rename (![0, 1] : Fin 2 → Fin 4) (MvPolynomial.X 1))
            rw [hevF_X1, MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']; rfl
      · change Polynomial.eval₂ _ _ Polynomial.X = MvPolynomial.eval₂Hom _ _ (polyR01ToMv4 L 3 Polynomial.X)
        rw [Polynomial.eval₂_X, hpolyR01_X, MvPolynomial.eval₂Hom_X']; rfl
    have h2 := RingHom.congr_fun hcomp P₃
    change Polynomial.eval₂ (Polynomial.C.comp evF) Polynomial.X P₃ =
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X]
        (polyR01ToMv4 L 3 P₃) at h2
    rw [h2, polyR01ToMv4_homogToPolyR01 (Or.inr ⟨rfl, rfl⟩) hH₃_hom hH₃_no2]
  have hp₂F_deg : p₂F.natDegree = m := by rw [← hp₂F_eq, hP₂_monic.natDegree_map, hP₂_deg]
  have hp₃F_deg : p₃F.natDegree = m := by rw [← hp₃F_eq, hP₃_monic.natDegree_map, hP₃_deg]
  change evF g₀₁ = mvMu ![p₂F, p₃F] (dehomF Φ)
  conv_rhs => rw [Φ.as_sum, map_sum, map_sum]
  rw [show g₀₁ = _ from rfl, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_mul, map_mul]
  have hev_01 : evF (MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (Φ.coeff e)) =
      algebraMap L F (Φ.coeff e) * z ^ e 1 := by
    rw [MvPolynomial.monomial_eq, map_mul, hevF_C,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two, map_mul, map_pow, map_pow,
      hevF_X0, hevF_X1]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
      add_zero, zero_add, one_pow, one_mul]
  have hev_2 : evF (((Polynomial.X ^ e 2 : Polynomial R₀₁) %ₘ P₂).coeff (m - 1)) =
      uniMu p₂F (Polynomial.X ^ e 2) := by
    rw [← Polynomial.coeff_map, Polynomial.map_modByMonic evF hP₂_monic, hp₂F_eq, Polynomial.map_pow,
      Polynomial.map_X]
    change ((Polynomial.X ^ e 2 : Polynomial F) %ₘ p₂F).coeff (m - 1) =
      ((Polynomial.X ^ e 2 : Polynomial F) %ₘ p₂F).coeff (p₂F.natDegree - 1)
    rw [hp₂F_deg]
  have hev_3 : evF (((Polynomial.X ^ e 3 : Polynomial R₀₁) %ₘ P₃).coeff (m - 1)) =
      uniMu p₃F (Polynomial.X ^ e 3) := by
    rw [← Polynomial.coeff_map, Polynomial.map_modByMonic evF hP₃_monic, hp₃F_eq, Polynomial.map_pow,
      Polynomial.map_X]
    change ((Polynomial.X ^ e 3 : Polynomial F) %ₘ p₃F).coeff (m - 1) =
      ((Polynomial.X ^ e 3 : Polynomial F) %ₘ p₃F).coeff (p₃F.natDegree - 1)
    rw [hp₃F_deg]
  rw [hev_01, hev_2, hev_3]
  have hdehom_mon : dehomF (MvPolynomial.monomial e (Φ.coeff e)) =
      MvPolynomial.monomial (Finsupp.single 0 (e 2) + Finsupp.single 1 (e 3))
        (algebraMap L F (Φ.coeff e) * z ^ e 1) := by
    dsimp only [dehomF]
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
      Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_four,
      map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    simp only [MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
      one_pow, one_mul, RingHom.comp_apply]
    rw [← mul_assoc, ← map_pow MvPolynomial.C z (e 1), ← mul_assoc, ← map_mul MvPolynomial.C,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul, mul_one]
  rw [hdehom_mon, mvMu_monomial, Fin.prod_univ_two]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
    add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, mul_assoc]

/-- **Homogeneous Upper-Triangular Trace Bridge (`upperTriangular_mvMu_eq_algRes`):**
Given a degree-37 Artinian representation `X_i^37 = ∑_j A_{ij} f_j` (`degs = ![2, 3, 4, 4]`),
homogeneous degree-`m ≥ 3` monic elimination polynomials `H₂ = B₂₀ f₀ + B₂₁ f₁` (no `X₃`) and
`H₃ = B₃₀ f₀ + B₃₁ f₁` (no `X₂`), and a degree-9 numerator `testNum`, the 2-variable Frobenius trace
`mvMu (![p₂F, p₃F]) (dehomF Φ)` lies in `L[X] ⊂ F = Frac(L[X])` as a polynomial `resPoly ∈ L[X]`
whose `X^36`-coefficient equals **`+algRes 37 A testNum`**! -/
theorem upperTriangular_mvMu_eq_algRes
    {L F : Type*} [Field L] [Field F] [Algebra L F] [Algebra (Polynomial L) F]
    [IsScalarTower L (Polynomial L) F] [IsFractionRing (Polynomial L) F]
    {f : Fin 4 → MvPolynomial (Fin 4) L}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) L))
    (hA_hom : ∀ i j : Fin 4, (A i j).IsHomogeneous (37 - (![2, 3, 4, 4] : Fin 4 → ℕ) j))
    (hA_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) L) ^ 37 = ∑ j : Fin 4, A i j * f j)
    {m : ℕ} (hm : 3 ≤ m)
    {H₂ H₃ B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) L}
    (hH₂_hom : H₂.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0)
    (hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1)
    (hB₂₀_hom : B₂₀.IsHomogeneous (m - 2)) (hB₂₁_hom : B₂₁.IsHomogeneous (m - 3))
    (hH₂_eq : H₂ = B₂₀ * f 0 + B₂₁ * f 1)
    (hH₃_hom : H₃.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃.support, e 2 = 0)
    (hH₃_monic : H₃.coeff (Finsupp.single 3 m) = 1)
    (hB₃₀_hom : B₃₀.IsHomogeneous (m - 2)) (hB₃₁_hom : B₃₁.IsHomogeneous (m - 3))
    (hH₃_eq : H₃ = B₃₀ * f 0 + B₃₁ * f 1)
    {testNum : MvPolynomial (Fin 4) L} (htest_hom : testNum.IsHomogeneous 9) :
    let z : F := algebraMap (Polynomial L) F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0] H₂
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X] H₃
    let Φ : MvPolynomial (Fin 4) L :=
      (B₂₀ * B₃₁ - B₂₁ * B₃₀) * (A 0 2 * A 1 3 - A 0 3 * A 1 2) * testNum
    ∃ resPoly : Polynomial L,
      algebraMap (Polynomial L) F resPoly = mvMu ![p₂F, p₃F] (dehomF Φ) ∧
      resPoly.coeff 36 = algRes 37 A testNum := by
  classical
  intro z dehomF p₂F p₃F Φ
  let P₂ : Polynomial (MvPolynomial (Fin 2) L) := homogToPolyR01 m 2 H₂
  let P₃ : Polynomial (MvPolynomial (Fin 2) L) := homogToPolyR01 m 3 H₃
  have ⟨hP₂_monic, hP₂_deg⟩ := homogToPolyR01_monic (Or.inl ⟨rfl, rfl⟩) hH₂_hom hH₂_no3 hH₂_monic
  have ⟨hP₃_monic, hP₃_deg⟩ := homogToPolyR01_monic (Or.inr ⟨rfl, rfl⟩) hH₃_hom hH₃_no2 hH₃_monic
  have hP₂_hom := homogToPolyR01_coeff_hom (Or.inl ⟨rfl, rfl⟩) hH₂_hom hH₂_no3
  have hP₃_hom := homogToPolyR01_coeff_hom (Or.inr ⟨rfl, rfl⟩) hH₃_hom hH₃_no2
  let g₀₁ : MvPolynomial (Fin 2) L := ∑ e ∈ Φ.support,
    MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (Φ.coeff e) *
      (((Polynomial.X ^ e 2 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 2 H₂).coeff (m - 1)) *
      (((Polynomial.X ^ e 3 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 3 H₃).coeff (m - 1))
  have hg₀₁_coeff_gen : ∀ (d_pow K_pow : ℕ) (hd : 1 ≤ d_pow) (hKd : 2 * d_pow - 1 ≤ K_pow),
      (∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) L) ^ d_pow = ∑ j : Fin 4, A i j * f j) →
      g₀₁.coeff (Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) = algRes d_pow A testNum := by
    intro d_pow K_pow hd hKd hA_eq'
    let J₀₁ : Ideal (MvPolynomial (Fin 2) L) :=
      Ideal.span ({MvPolynomial.X 0 ^ d_pow, MvPolynomial.X 1 ^ d_pow} : Set (MvPolynomial (Fin 2) L))
    have hpowK_2 := upperTriangular_pow_mem_J01 hP₂_monic hP₂_deg hP₂_hom K_pow d_pow hKd
    have hpowK_3 := upperTriangular_pow_mem_J01 hP₃_monic hP₃_deg hP₃_hom K_pow d_pow hKd
    let Q₂_poly := powQuot (homogToPolyR01 m 2 H₂) m K_pow
    let Q₃_poly := powQuot (homogToPolyR01 m 3 H₃) m K_pow
    have halgRes_eq := upperTriangular_algRes_eq_targetExp d_pow K_pow hd hKd A hA_eq' hm
      hH₂_hom hH₂_no3 hH₂_monic hH₂_eq hH₃_hom hH₃_no2 hH₃_monic hH₃_eq testNum
    let g_pq : MvPolynomial (Fin 2) L := ∑ e ∈ Φ.support,
      MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (Φ.coeff e) *
        ((Polynomial.X ^ e 2 * Q₂_poly).coeff (K_pow * m - 1)) *
        ((Polynomial.X ^ e 3 * Q₃_poly).coeff (K_pow * m - 1))
    have hg_pq_coeff : g_pq.coeff (Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) =
        algRes d_pow A testNum := by
      rw [halgRes_eq]
      exact upperTriangular_g_pq_coeff_eq d_pow K_pow m Q₂_poly Q₃_poly Φ
    have hK_pos : 1 ≤ K_pow := by omega
    have hdiff_mem : g_pq - g₀₁ ∈ J₀₁ := by
      rw [show g_pq - g₀₁ = ∑ e ∈ Φ.support,
          MvPolynomial.monomial (Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1)) (Φ.coeff e) *
            (((Polynomial.X ^ e 2 * Q₂_poly).coeff (K_pow * m - 1)) * ((Polynomial.X ^ e 3 * Q₃_poly).coeff (K_pow * m - 1)) -
             (((Polynomial.X ^ e 2 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 2 H₂).coeff (m - 1)) *
               (((Polynomial.X ^ e 3 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 3 H₃).coeff (m - 1))) by
        simp only [g_pq, g₀₁, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun e _ => by ring]
      refine Ideal.sum_mem J₀₁ fun e _ => Ideal.mul_mem_left J₀₁ _ ?_
      have h2 := coeff_mul_powQuot_sub_modByMonic_mem (d := m) (K := K_pow) (J := J₀₁)
        hP₂_monic hP₂_deg (by omega) hK_pos hpowK_2 (Polynomial.X ^ e 2)
      have h3 := coeff_mul_powQuot_sub_modByMonic_mem (d := m) (K := K_pow) (J := J₀₁)
        hP₃_monic hP₃_deg (by omega) hK_pos hpowK_3 (Polynomial.X ^ e 3)
      rw [show m * K_pow = K_pow * m by ring] at h2 h3
      have hmul_sub :
          ((Polynomial.X ^ e 2 * Q₂_poly).coeff (K_pow * m - 1)) * ((Polynomial.X ^ e 3 * Q₃_poly).coeff (K_pow * m - 1)) -
          (((Polynomial.X ^ e 2 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 2 H₂).coeff (m - 1)) *
            (((Polynomial.X ^ e 3 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 3 H₃).coeff (m - 1)) =
          (((Polynomial.X ^ e 2 * Q₂_poly).coeff (K_pow * m - 1)) -
            (((Polynomial.X ^ e 2 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 2 H₂).coeff (m - 1))) *
            ((Polynomial.X ^ e 3 * Q₃_poly).coeff (K_pow * m - 1)) +
          (((Polynomial.X ^ e 2 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 2 H₂).coeff (m - 1)) *
            (((Polynomial.X ^ e 3 * Q₃_poly).coeff (K_pow * m - 1)) -
              (((Polynomial.X ^ e 3 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ homogToPolyR01 m 3 H₃).coeff (m - 1))) := by ring
      rw [hmul_sub]
      exact Ideal.add_mem J₀₁ (Ideal.mul_mem_right _ J₀₁ h2) (Ideal.mul_mem_left J₀₁ _ h3)
    have hJ01_coeff : ∀ h ∈ J₀₁, h.coeff (Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) = 0 := by
      intro h hh
      rw [Ideal.mem_span_pair] at hh
      obtain ⟨u, v, rfl⟩ := hh
      rw [MvPolynomial.coeff_add, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.coeff_mul_monomial', MvPolynomial.coeff_mul_monomial']
      have hnot0 : ¬ (Finsupp.single (0 : Fin 2) d_pow ≤ Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) := by
        intro hle; have := hle 0; simp at this; omega
      have hnot1 : ¬ (Finsupp.single (1 : Fin 2) d_pow ≤ Finsupp.single 0 (d_pow - 1) + Finsupp.single 1 (d_pow - 1)) := by
        intro hle; have := hle 1; simp at this; omega
      rw [if_neg hnot0, if_neg hnot1, add_zero]
    have hsub0 := hJ01_coeff (g_pq - g₀₁) hdiff_mem
    rw [MvPolynomial.coeff_sub, sub_eq_zero] at hsub0
    rw [← hsub0, hg_pq_coeff]
  have hg₀₁_coeff36 : g₀₁.coeff (Finsupp.single 0 36 + Finsupp.single 1 36) = algRes 37 A testNum :=
    hg₀₁_coeff_gen 37 73 (by decide) (by decide) hA_eq
  have hΦ_hom : Φ.IsHomogeneous (2 * m + 70) := by
    have hB2031 : (B₂₀ * B₃₁).IsHomogeneous (2 * m - 5) := by
      rw [show 2 * m - 5 = (m - 2) + (m - 3) by omega]; exact hB₂₀_hom.mul hB₃₁_hom
    have hB2130 : (B₂₁ * B₃₀).IsHomogeneous (2 * m - 5) := by
      rw [show 2 * m - 5 = (m - 3) + (m - 2) by omega]; exact hB₂₁_hom.mul hB₃₀_hom
    have hA0213 : (A 0 2 * A 1 3).IsHomogeneous 66 := by simpa using (hA_hom 0 2).mul (hA_hom 1 3)
    have hA0312 : (A 0 3 * A 1 2).IsHomogeneous 66 := by simpa using (hA_hom 0 3).mul (hA_hom 1 2)
    have htot := ((hB2031.sub hB2130).mul (hA0213.sub hA0312)).mul htest_hom
    have hdeg_eq : (2 * m - 5) + 66 + 9 = 2 * m + 70 := by omega
    rwa [hdeg_eq] at htot
  have hg₀₁_hom : g₀₁.IsHomogeneous 72 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
    have hdeg_e := hΦ_hom (MvPolynomial.mem_support_iff.mp he)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp), Fin.sum_univ_four] at hdeg_e
    simp at hdeg_e
    by_cases h2 : m - 1 ≤ e 2
    · by_cases h3 : m - 1 ≤ e 3
      · have h01 : (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1))
            (Φ.coeff e)).IsHomogeneous (e 0 + e 1) := by
          apply MvPolynomial.isHomogeneous_monomial
          change ∑ i ∈ (Finsupp.single (0 : Fin 2) (e 0) + Finsupp.single 1 (e 1)).support, _ = e 0 + e 1
          rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => Finsupp.notMem_support_iff.mp hi),
            Fin.sum_univ_two]
          simp
        have hm2 := modByMonic_X_pow_coeff_hom hP₂_monic hP₂_deg hP₂_hom (e 2) (m - 1) h2
        have hm3 := modByMonic_X_pow_coeff_hom hP₃_monic hP₃_deg hP₃_hom (e 3) (m - 1) h3
        have htot := (h01.mul hm2).mul hm3
        rwa [show e 0 + e 1 + (e 2 - (m - 1)) + (e 3 - (m - 1)) = 72 by omega] at htot
      · have hzero : ((Polynomial.X ^ e 3 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P₃).coeff (m - 1) = 0 := by
          rw [(Polynomial.modByMonic_eq_self_iff hP₃_monic).mpr (by
            rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP₃_monic.ne_zero, hP₃_deg]
            exact_mod_cast (show e 3 < m by omega)), Polynomial.coeff_X_pow, if_neg (by omega)]
        rw [hzero, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
    · have hzero : ((Polynomial.X ^ e 2 : Polynomial (MvPolynomial (Fin 2) L)) %ₘ P₂).coeff (m - 1) = 0 := by
        rw [(Polynomial.modByMonic_eq_self_iff hP₂_monic).mpr (by
          rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hP₂_monic.ne_zero, hP₂_deg]
          exact_mod_cast (show e 2 < m by omega)), Polynomial.coeff_X_pow, if_neg (by omega)]
      rw [hzero, mul_zero, zero_mul]; exact MvPolynomial.isHomogeneous_zero _ _ _
  exact ⟨eval01ToPoly L g₀₁,
    upperTriangular_eval_g01_eq_mvMu hH₂_hom hH₂_no3 hH₂_monic hH₃_hom hH₃_no2 hH₃_monic,
    (eval01ToPoly_coeff_of_homog hg₀₁_hom 36 (by omega)).trans hg₀₁_coeff36⟩

end UpperTriangularTraceProof

end FptGlobalOneForm

end

open FptGlobalOneForm

universe u

theorem solution
    {L F : Type u} [Field L] [Field F] [Algebra L F] [Algebra (Polynomial L) F]
    [IsScalarTower L (Polynomial L) F] [IsFractionRing (Polynomial L) F]
    {f : Fin 4 → MvPolynomial (Fin 4) L}
    (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) L))
    (hA_hom : ∀ i j : Fin 4, (A i j).IsHomogeneous (37 - (![2, 3, 4, 4] : Fin 4 → ℕ) j))
    (hA_eq : ∀ i : Fin 4, (MvPolynomial.X i : MvPolynomial (Fin 4) L) ^ 37 = ∑ j : Fin 4, A i j * f j)
    {m : ℕ} (hm : 3 ≤ m)
    {H₂ H₃ B₂₀ B₂₁ B₃₀ B₃₁ : MvPolynomial (Fin 4) L}
    (hH₂_hom : H₂.IsHomogeneous m) (hH₂_no3 : ∀ e ∈ H₂.support, e 3 = 0)
    (hH₂_monic : H₂.coeff (Finsupp.single 2 m) = 1)
    (hB₂₀_hom : B₂₀.IsHomogeneous (m - 2)) (hB₂₁_hom : B₂₁.IsHomogeneous (m - 3))
    (hH₂_eq : H₂ = B₂₀ * f 0 + B₂₁ * f 1)
    (hH₃_hom : H₃.IsHomogeneous m) (hH₃_no2 : ∀ e ∈ H₃.support, e 2 = 0)
    (hH₃_monic : H₃.coeff (Finsupp.single 3 m) = 1)
    (hB₃₀_hom : B₃₀.IsHomogeneous (m - 2)) (hB₃₁_hom : B₃₁.IsHomogeneous (m - 3))
    (hH₃_eq : H₃ = B₃₀ * f 0 + B₃₁ * f 1)
    {testNum : MvPolynomial (Fin 4) L} (htest_hom : testNum.IsHomogeneous 9) :
    let z : F := algebraMap (Polynomial L) F Polynomial.X
    let dehomF : MvPolynomial (Fin 4) L →+* MvPolynomial (Fin 2) F :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap L F))
        ![1, MvPolynomial.C z, MvPolynomial.X 0, MvPolynomial.X 1]
    let p₂F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, Polynomial.X, 0] H₂
    let p₃F : Polynomial F :=
      MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap L F)) ![1, Polynomial.C z, 0, Polynomial.X] H₃
    let Φ : MvPolynomial (Fin 4) L :=
      (B₂₀ * B₃₁ - B₂₁ * B₃₀) * (A 0 2 * A 1 3 - A 0 3 * A 1 2) * testNum
    ∃ resPoly : Polynomial L,
      algebraMap (Polynomial L) F resPoly = mvMu ![p₂F, p₃F] (dehomF Φ) ∧
      resPoly.coeff 36 = algRes 37 A testNum :=
  FptGlobalOneForm.upperTriangular_mvMu_eq_algRes A hA_hom hA_eq hm hH₂_hom hH₂_no3 hH₂_monic hB₂₀_hom hB₂₁_hom hH₂_eq hH₃_hom hH₃_no2 hH₃_monic hB₃₀_hom hB₃₁_hom hH₃_eq htest_hom
