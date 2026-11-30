-- Prove2me | Definitions.hex_9f.hex_dc.Def_KCF_BSD_4
-- name    : KCF_BSD_4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:58:11.611124+00:00
-- url     : https://prove2.me/theorems/9fdcc4fc-af9a-487d-b3ce-edcca19ac384
-- title:
--   List bootstrap (Theorem 5.1), continuation part 4
-- statement:
--   Continuation part 4 of 8 of the machine-checked proof of the list-to-list bootstrap (Theorem 5.1, Algorithm 2), following `KCF_BSB_1`–`KCF_BSB_4`. This part contains exponential estimates, the existence of suitable parameters $r, D_0, L_1$, and the costs of the set-up and of the whole loop.
--
--   Together with the earlier parts, these files prove that, given a bounded-degree list-colouring solver running in $O^*(C^n)$ time with $C<2$, a two-block solver running in $O^*(2^{n-|A_Q|}+2^{n-|B_R|})$ time, and a seed solver running in $O^*(C_S^n)$ time with $C_S<2$, there is $\varepsilon>0$ such that $k$-list colouring is decided by a randomized RAM program in $O^*((2-\varepsilon)^n)$ time with one-sided error $e^{-n}$.
--
--   **Formalization Note** Programs are programs of the integer RAM `CongruencyTU`; this file bundles definitions with the supporting lemmas they need and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5.2, proof of Theorem 5.1 (General bootstrap), pp. 22-24, and Algorithm 2

import Mathlib
import Definitions.hex_81.hex_ea.Def_KCF_BSD_3

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem outputOf_init (x : List ℤ) : outputOf (initState x) = x := by
  unfold outputOf readBlock initState
  simp only [if_pos rfl, Int.toNat_natCast]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [if_neg (by omega), show 0 + 1 + i - 1 = i by omega, List.getD_eq_getElem _ _ (by simpa using h1)]

def I1 : ListInstance := ⟨1, ⊥, fun _ => {0}⟩

theorem I1_len : 2 ≤ (encList I1).length := by
  unfold encList
  simp only [List.length_append, List.length_cons, length_adjBits]
  show 2 ≤ 1 * 1 + 1 + _
  omega

theorem C_pos {k : ℕ} (hk : 1 ≤ k) {α Δ : ℝ} (hα : α ≤ 1) (hΔ : 0 ≤ Δ) {P : Program} {p q : Polynomial ℕ}
    {C : ℝ}
    (h : RandDecidesBy P p q encList ListInstance.n (fun J => MaxListLE k J ∧ IsBoundedGraph α Δ J.G)
      ListColorable (fun J => C ^ J.n) (expErr 1) zeroErr) : 0 < C := by
  by_contra hC
  push_neg at hC
  have hD : MaxListLE k I1 ∧ IsBoundedGraph α Δ I1.G := by
    refine ⟨fun v => by simp [I1]; omega, ?_⟩
    unfold IsBoundedGraph
    have hdeg : ∀ v : Fin I1.n, I1.G.degree v = 0 := fun v => by
      have := SimpleGraph.degree_lt_card_verts (G := I1.G) v
      rw [Fintype.card_fin] at this
      change _ < 1 at this
      omega
    rw [Finset.filter_true_of_mem (fun v _ => by rw [hdeg v]; simpa using hΔ), Finset.card_univ,
      Fintype.card_fin]
    change α * ((1 : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ)
    simp only [Nat.cast_one, mul_one]; linarith
  have hcol : ListColorable I1 := ⟨fun _ => 0, fun v => by simp [I1], fun u v h => False.elim h⟩
  have hY := (h I1 hD).2.1 hcol
  have hB : budget p (encList I1) (C ^ I1.n) = 0 := by
    unfold budget
    apply Nat.ceil_eq_zero.mpr
    show _ * C ^ 1 ≤ 0
    rw [pow_one]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hC
  rw [hB] at hY
  have h0 : coinFrac P (encList I1) 0 (· = [1]) = 0 := by
    unfold coinFrac
    apply div_eq_zero_iff.mpr; left
    norm_cast
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_false_of_mem
    intro c _ hc
    change outputAfter P noOracle (extendCoins c) (encList I1) 0 = [1] at hc
    unfold outputAfter at hc
    rw [show run P noOracle (extendCoins c) (encList I1) 0 = initState (encList I1) from rfl,
      outputOf_init] at hc
    have := I1_len; rw [hc] at this; simp at this
  rw [h0] at hY
  have : expErr 1 I1.n < 1 := by
    unfold expErr; show Real.exp (-(1 * ((1 : ℕ) : ℝ))) < 1
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

theorem sigma_props (T : ℕ) (hT : 1 ≤ T) (C1 : ℝ) (hC : (1 : ℝ) / T ≤ (2 - C1) / 2) :
    (1 : ℝ) ≤ 2 - 1 / T ∧ (2 : ℝ) ^ (T - 1) ≤ (2 - 1 / T) ^ T ∧ (C1 + 2) / 2 ≤ 2 - 1 / T := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 : (1 : ℝ) / T ≤ 1 := by rw [div_le_one (by linarith)]; exact hT'
  refine ⟨by linarith, ?_, by linarith⟩
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (2 * T)) by
    have : (1 : ℝ) / (2 * T) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith) T
  have e1 : (2 : ℝ) - 1 / T = 2 * (1 + -(1 / (2 * T))) := by field_simp; ring
  have e2 : (1 : ℝ) + T * -(1 / (2 * T)) = 1 / 2 := by field_simp; ring
  rw [e2] at hb
  rw [e1, mul_pow]
  have e3 : (2 : ℝ) ^ T = 2 * 2 ^ (T - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [e3]
  nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (T - 1)]

theorem exp_bounds (r D0 L1 bb k n : ℕ) (CS C1 σ : ℝ) (hr : 1 ≤ r) (hD0 : 1 ≤ D0) (hL1 : 1 ≤ L1)
    (hrT : r ≤ D0 * L1) (hCS1 : 1 ≤ CS) (hCS2 : CS ≤ 2) (hC1 : 1 ≤ C1) (hC2 : C1 ≤ 2) (hk : 1 ≤ k)
    (hbb : bb ≤ 2 ^ (r - 1))
    (hσ1 : 1 ≤ σ) (hσT : (2 : ℝ) ^ (D0 * L1 - 1) ≤ σ ^ (D0 * L1)) (hσC : (C1 + 2) / 2 ≤ σ)
    (hA : (2 : ℝ) ^ (r - 1) * CS ^ (D0 * L1) ≤ 2 ^ (D0 * L1 - 1))
    (hB : (2 : ℝ) ^ r * (k : ℝ) ^ (r + 1) * C1 ^ D0 ≤ ((C1 + 2) / 2) ^ D0) :
    (bb : ℝ) ^ (n / D0 / L1 + 1) * CS ^ n ≤ bb * 2 ^ (D0 * L1) * σ ^ n ∧
    (bb : ℝ) ^ (n / D0 / L1 + 1) * (k : ℝ) ^ (n / D0 * (r + 1)) * C1 ^ n ≤ bb * 2 ^ (D0 * L1) * σ ^ n ∧
    (bb : ℝ) ^ (n / D0 / L1 + 1) * 2 ^ (n - r * (n / D0 / L1)) ≤ bb * 2 ^ (D0 * L1) * σ ^ n ∧
    (bb : ℝ) ^ (n / D0 / L1 + 1) ≤ bb * 2 ^ (D0 * L1) * σ ^ n := by
  set T := D0 * L1 with hTd
  set ℓ := n / D0 / L1 with hℓ
  set m := n / D0 with hm
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hℓT : ℓ = n / T := by rw [hℓ, Nat.div_div_eq_div_mul]
  obtain ⟨s, hs, hn⟩ : ∃ s, s < T ∧ n = T * ℓ + s := ⟨n % T, Nat.mod_lt _ (by omega), by
    rw [hℓT]; exact (Nat.div_add_mod n T).symm⟩
  obtain ⟨s', hs', hn'⟩ : ∃ s', s' < D0 ∧ n = D0 * m + s' := ⟨n % D0, Nat.mod_lt _ (by omega), by
    rw [hm]; exact (Nat.div_add_mod n D0).symm⟩
  have hℓm : ℓ ≤ m := by rw [hℓ, hm]; exact Nat.div_le_self _ _
  have hσ0 : (0 : ℝ) ≤ σ := by linarith
  have hbb0 : (0 : ℝ) ≤ bb := by positivity
  have hpb : (bb : ℝ) ^ ℓ ≤ (2 ^ (r - 1)) ^ ℓ := pow_le_pow_left₀ hbb0 (by exact_mod_cast hbb) ℓ
  have hσn : σ ^ (T * ℓ) ≤ σ ^ n := pow_le_pow_right₀ hσ1 (by omega)
  have hσTℓ : ((2 : ℝ) ^ (T - 1)) ^ ℓ ≤ σ ^ (T * ℓ) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hσT ℓ
  have h2T : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  have hK : (bb : ℝ) ≤ bb * 2 ^ T := le_mul_of_one_le_right hbb0 h2T
  have e0 : (bb : ℝ) ^ (ℓ + 1) = bb * bb ^ ℓ := by ring

  have hd : (bb : ℝ) ^ ℓ ≤ σ ^ n := by
    calc (bb : ℝ) ^ ℓ ≤ (2 ^ (r - 1)) ^ ℓ := hpb
      _ ≤ (2 ^ (T - 1)) ^ ℓ := pow_le_pow_left₀ (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by omega)) ℓ
      _ ≤ σ ^ n := hσTℓ.trans hσn
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    have hCs : CS ^ s ≤ 2 ^ T := (pow_le_pow_left₀ (by linarith) hCS2 s).trans
      (pow_le_pow_right₀ (by norm_num) hs.le)
    have : (bb : ℝ) ^ ℓ * CS ^ n ≤ 2 ^ T * σ ^ n := by
      rw [hn, pow_add, pow_mul]
      calc (bb : ℝ) ^ ℓ * ((CS ^ T) ^ ℓ * CS ^ s) ≤ (2 ^ (r - 1)) ^ ℓ * ((CS ^ T) ^ ℓ * 2 ^ T) :=
            mul_le_mul hpb (mul_le_mul_of_nonneg_left hCs (by positivity)) (by positivity) (by positivity)
        _ = (2 ^ (r - 1) * CS ^ T) ^ ℓ * 2 ^ T := by ring
        _ ≤ (2 ^ (T - 1)) ^ ℓ * 2 ^ T :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hA ℓ) (by positivity)
        _ ≤ σ ^ (T * ℓ) * 2 ^ T := mul_le_mul_of_nonneg_right hσTℓ (by positivity)
        _ ≤ 2 ^ T * σ ^ (T * ℓ + s) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hσ1 (by omega)) (by positivity)
    rw [e0, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left this hbb0
  ·
    have hpb2 : (bb : ℝ) ^ ℓ ≤ (2 ^ r) ^ m := hpb.trans (by
      rw [← pow_mul, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) hℓm))
    have hCs : C1 ^ s' ≤ 2 ^ T := (pow_le_pow_left₀ (by linarith) hC2 s').trans
      (pow_le_pow_right₀ (by norm_num) (by
        have : D0 ≤ T := by rw [hTd]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega))
    have hσD : (((C1 + 2) / 2) ^ D0) ^ m ≤ σ ^ n := by
      rw [← pow_mul]
      exact (pow_le_pow_left₀ (by linarith) hσC _).trans (pow_le_pow_right₀ hσ1 (by omega))
    have : (bb : ℝ) ^ ℓ * (k : ℝ) ^ (m * (r + 1)) * C1 ^ n ≤ 2 ^ T * σ ^ n := by
      rw [hn', pow_add, pow_mul C1 D0 m]
      calc (bb : ℝ) ^ ℓ * (k : ℝ) ^ (m * (r + 1)) * ((C1 ^ D0) ^ m * C1 ^ s')
          ≤ (2 ^ r) ^ m * (k : ℝ) ^ (m * (r + 1)) * ((C1 ^ D0) ^ m * 2 ^ T) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hpb2 (by positivity))
              (mul_le_mul_of_nonneg_left hCs (by positivity)) (by positivity) (by positivity)
        _ = (2 ^ r * (k : ℝ) ^ (r + 1) * C1 ^ D0) ^ m * 2 ^ T := by
            rw [mul_pow, mul_pow, ← pow_mul (k : ℝ) (r + 1) m, mul_comm (r + 1) m]; ring
        _ ≤ (((C1 + 2) / 2) ^ D0) ^ m * 2 ^ T :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hB m) (by positivity)
        _ ≤ σ ^ n * 2 ^ T := mul_le_mul_of_nonneg_right hσD (by positivity)
        _ = 2 ^ T * σ ^ (D0 * m + s') := by rw [← hn']; ring
    rw [e0]
    calc (bb : ℝ) * bb ^ ℓ * (k : ℝ) ^ (m * (r + 1)) * C1 ^ n
        = bb * (bb ^ ℓ * (k : ℝ) ^ (m * (r + 1)) * C1 ^ n) := by ring
      _ ≤ bb * (2 ^ T * σ ^ n) := mul_le_mul_of_nonneg_left this hbb0
      _ = bb * 2 ^ T * σ ^ n := by ring
  ·
    have hrℓ : r * ℓ ≤ T * ℓ := Nat.mul_le_mul_right _ hrT
    have hℓr : ℓ ≤ r * ℓ := Nat.le_mul_of_pos_left _ (by omega)
    have e1 : (r - 1) * ℓ = r * ℓ - ℓ := by rw [Nat.sub_mul, one_mul]
    have e2 : (T - 1) * ℓ = T * ℓ - ℓ := by rw [Nat.sub_mul, one_mul]
    have hex : (r - 1) * ℓ + (n - r * ℓ) = (T - 1) * ℓ + s := by rw [e1, e2]; omega
    have : (bb : ℝ) ^ ℓ * 2 ^ (n - r * ℓ) ≤ 2 ^ T * σ ^ n := by
      calc (bb : ℝ) ^ ℓ * 2 ^ (n - r * ℓ) ≤ (2 ^ (r - 1)) ^ ℓ * 2 ^ (n - r * ℓ) :=
            mul_le_mul_of_nonneg_right hpb (by positivity)
        _ = (2 ^ (T - 1)) ^ ℓ * 2 ^ s := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, hex]
        _ ≤ σ ^ (T * ℓ) * 2 ^ T := mul_le_mul hσTℓ (pow_le_pow_right₀ (by norm_num) hs.le)
            (by positivity) (by positivity)
        _ ≤ 2 ^ T * σ ^ n := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hσn (by positivity)
    rw [e0, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left this hbb0
  · rw [e0]
    calc (bb : ℝ) * bb ^ ℓ ≤ bb * σ ^ n := mul_le_mul_of_nonneg_left hd hbb0
      _ ≤ bb * 2 ^ T * σ ^ n := mul_le_mul_of_nonneg_right hK (by positivity)

theorem r_exists (X : ℝ) (hX : 0 ≤ X) : ∃ r : ℕ, 1 ≤ r ∧ X * (4 / 3 : ℝ) ^ r + 1 ≤ 2 ^ (r - 1) := by
  refine ⟨⌈4 * X⌉₊ + 2, by omega, ?_⟩
  set r := ⌈4 * X⌉₊ + 2 with hr
  have hr4 : 4 * X + 2 ≤ (r : ℝ) := by rw [hr]; push_cast; linarith [Nat.le_ceil (4 * X)]
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2 by norm_num) r
  have e : (2 : ℝ) ^ (r - 1) = (4 / 3) ^ r * ((1 + 1 / 2) ^ r / 2) := by
    have h1 : (4 / 3 : ℝ) ^ r * (1 + 1 / 2) ^ r = 2 ^ r := by rw [← mul_pow]; norm_num
    have h2 : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ']; congr 1
    rw [show (4 / 3 : ℝ) ^ r * ((1 + 1 / 2) ^ r / 2) = ((4 / 3 : ℝ) ^ r * (1 + 1 / 2) ^ r) / 2 by ring, h1, h2]
    ring
  rw [e]
  have h43 : (1 : ℝ) ≤ (4 / 3) ^ r := one_le_pow₀ (by norm_num)
  have : X + 1 ≤ (1 + 1 / 2) ^ r / 2 := by linarith
  nlinarith

theorem pow_small (ρ a : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (ha : 0 < a) : ∃ N : ℕ, ∀ n, N ≤ n → ρ ^ n ≤ a := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha h1
  exact ⟨N, fun n hn => (pow_le_pow_of_le_one h0 h1.le hn).trans hN.le⟩

theorem one_sub_pow_le (q : ℝ) (N n : ℕ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : (n : ℝ) ≤ q * N) :
    (1 - q) ^ N ≤ expErr 1 n := by
  unfold expErr
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  calc (1 - q) ^ N ≤ Real.exp (-q) ^ N := pow_le_pow_left₀ (by linarith) h1 N
    _ = Real.exp (-(q * N)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-(1 * n)) := Real.exp_le_exp.mpr (by linarith)

theorem D0_exists (Z C1 : ℝ) (hZ : 0 < Z) (hC1 : 1 ≤ C1) (hC2 : C1 < 2) (A : ℕ) :
    ∃ D0 : ℕ, A ≤ D0 ∧ 1 ≤ D0 ∧ Z * C1 ^ D0 ≤ ((C1 + 2) / 2) ^ D0 := by
  have hC0 : 0 < (C1 + 2) / 2 := by linarith
  obtain ⟨N, hN⟩ := pow_small (C1 / ((C1 + 2) / 2)) (1 / Z) (by positivity)
    (by rw [div_lt_one hC0]; linarith) (by positivity)
  refine ⟨max N (max A 1), by omega, by omega, ?_⟩
  have h := hN (max N (max A 1)) (le_max_left _ _)
  rw [div_pow, div_le_div_iff₀ (by positivity) hZ] at h
  linarith

theorem L1_exists (r D0 : ℕ) (CS C1 : ℝ) (hr : 1 ≤ r) (hD0 : 1 ≤ D0) (hCS1 : 1 ≤ CS) (hCS : CS < 2) (hC2 : C1 < 2) (A : ℕ) :
    ∃ L1 : ℕ, A ≤ L1 ∧ 1 ≤ L1 ∧ (2 : ℝ) ^ (r - 1) * CS ^ (D0 * L1) ≤ 2 ^ (D0 * L1 - 1) ∧
      (1 : ℝ) / (D0 * L1 : ℕ) ≤ (2 - C1) / 2 := by
  obtain ⟨N, hN⟩ := pow_small (CS / 2) (1 / 2 ^ r) (by positivity) (by linarith) (by positivity)
  refine ⟨max N (max A (⌈2 / (2 - C1)⌉₊ + 1)), by omega, by omega, ?_, ?_⟩
  · set L1 := max N (max A (⌈2 / (2 - C1)⌉₊ + 1))
    have hT : N ≤ D0 * L1 := le_trans (le_max_left _ _) (Nat.le_mul_of_pos_left _ (by omega))
    have h := hN _ hT
    have hT1 : 1 ≤ D0 * L1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h
    have e1 : (2 : ℝ) ^ (D0 * L1) = 2 * 2 ^ (D0 * L1 - 1) := by rw [← pow_succ']; congr 1; omega
    have e2 : (2 : ℝ) ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e1, e2] at h
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (r - 1), pow_pos (show (0 : ℝ) < 2 by norm_num) (D0 * L1 - 1)]
  · set L1 := max N (max A (⌈2 / (2 - C1)⌉₊ + 1))
    have h1 : (⌈2 / (2 - C1)⌉₊ : ℝ) + 1 ≤ (D0 * L1 : ℕ) := by
      have : ⌈2 / (2 - C1)⌉₊ + 1 ≤ D0 * L1 :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (Nat.le_mul_of_pos_left _ (by omega))
      exact_mod_cast this
    have h2 := Nat.le_ceil (2 / (2 - C1))
    have hpos : (0 : ℝ) < (D0 * L1 : ℕ) := by linarith [Nat.cast_nonneg (α := ℝ) ⌈2 / (2 - C1)⌉₊]
    rw [div_le_div_iff₀ hpos (by norm_num), one_mul]
    rw [div_le_iff₀ (by linarith)] at h2
    nlinarith

end KColoringFaster.ListBootstrap.BS
end

section
open Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace KColoringFaster.ListBootstrap.BS
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc

theorem setall_cost (I : ListInstance) (d C D0 L1 M : ℕ) (hM : 4096 ≤ M) (hL : 2 * zL I + 2 ≤ M)
    (hE : C * (bitSize (encList I) + 1) ^ d ≤ M) (hd : d ≤ M) (hb : bitSize (encList I) + 1 ≤ M)
    (hℓ : I.n / D0 / L1 + 1 ≤ M) : CSETALL I d C D0 L1 ≤ M ^ 10 := by
  have h64 : 64 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hn : I.n ≤ M := by have := n_lt_zL I; omega
  have hNE : NE I ≤ M := by have := NE_le_zL I; omega
  have hzL : zL I ≤ M := by omega
  have hM1' : ∀ z, z ≤ M → z ≤ M ^ 1 := fun z h => by simpa using h
  have hc : ∀ z, z ≤ 4096 → z ≤ M ^ 1 := fun z h => by simpa using (show z ≤ M by omega)
  have ps : ∀ j e, j + 1 = e → 64 * M ^ j ≤ M ^ e := fun j e he => he ▸ pst M j h64
  have s1 := ps 1 2 rfl; have s2 := ps 2 3 rfl; have s3 := ps 3 4 rfl; have s4 := ps 4 5 rfl
  have s5 := ps 5 6 rfl; have s6 := ps 6 7 rfl; have s7 := ps 7 8 rfl; have s8 := ps 8 9 rfl
  have s9 := ps 9 10 rfl
  have sM : M ^ 1 = M := pow_one M
  have cA : CSETA I d C ≤ M ^ 6 := by
    unfold CSETA L31.CSETUP CSETUP
    have hL' : (encList I).length ≤ M := by unfold zL at hzL; exact hzL
    have hT : L31.SZP.cost + (1 + 1 + ((bitSize (encList I) + 1) * (L31.SZB.cost + (1 + 1) + 2) + 2)) ≤ M ^ 2 := by
      have : L31.SZP.cost ≤ 64 := by decide
      have : L31.SZB.cost + (1 + 1) + 2 ≤ 64 := by decide
      have : (bitSize (encList I) + 1) * (L31.SZB.cost + (1 + 1) + 2) ≤ M * 64 := Nat.mul_le_mul hb (by omega)
      have : M ^ 2 = M * M := by ring
      have : M * 4096 ≤ M * M := Nat.mul_le_mul_left _ hM
      omega
    have h1 := fcP M 1 2 4 _ 1 _ h64 le_rfl (by norm_num) (hM1' _ hL') (by omega) hT
    have h2 := fcP M 1 1 3 d 1 6 h64 le_rfl le_rfl (hM1' _ hd) (by omega) (hc _ (by norm_num))
    have h3 := fcP M 1 1 3 _ 1 4 h64 le_rfl le_rfl (hM1' _ hE) (by omega) (hc _ (by norm_num))
    have h4 := fcP M 1 1 3 (zL I) 1 (5 + (1 + 4)) h64 le_rfl le_rfl (hM1' _ hzL) (by omega) (hc _ (by norm_num))
    omega
  have cB : CSETB I ≤ M ^ 8 := by
    unfold CSETB CPARSE CREN CENP CFFP CRKP CDCP CFFS CRKS CPV
    have h1 := fcP M 1 1 3 (zL I) 1 CPK h64 le_rfl le_rfl (hM1' _ hzL) (by omega) (hc _ (by decide))
    have h2 := fcP M 1 4 6 I.n 1 (5 + 5 + 4 + forCost (zL I) 1 CPK) h64 le_rfl (by norm_num) (hM1' _ hn) (by omega)
      (by omega)
    have h3 := fcP M 1 1 3 (NE I) 1 (cIEQ (EVe 112) (EVe 110) + 4) h64 le_rfl le_rfl (hM1' _ hNE) (by omega)
      (hc _ (by decide))
    have h3' : cIEQ (.v 113) (.c 0) ≤ 64 := by decide
    have h4 := fcP M 1 4 6 (NE I) 1 (2 + forCost (NE I) 1 (cIEQ (EVe 112) (EVe 110) + 4) + cIEQ (.v 113) (.c 0) + (1 + 4))
      h64 le_rfl (by norm_num) (hM1' _ hNE) (by omega) (by omega)
    have h5 := fcP M 1 1 3 (NE I) 1 (CRKI + 4) h64 le_rfl le_rfl (hM1' _ hNE) (by omega) (hc _ (by decide))
    have h6 := fcP M 1 4 6 (NE I) 1 (2 + forCost (NE I) 1 (CRKI + 4) + (1 + 4))
      h64 le_rfl (by norm_num) (hM1' _ hNE) (by omega) (by omega)
    have h7 := fcP M 1 1 3 (NE I) 1 (5 + 4) h64 le_rfl le_rfl (hM1' _ hNE) (by omega) (hc _ (by norm_num))
    have h8 := fcP M 1 1 3 I.n 1 ((SZr (.v 166)).size + 1 + 4) h64 le_rfl le_rfl (hM1' _ hn) (by omega)
      (hc _ (by decide))
    have h9 := fcP M 1 4 6 I.n 1 ((2 + forCost I.n 1 ((SZr (.v 166)).size + 1 + 4)) + (1 + 4))
      h64 le_rfl (by norm_num) (hM1' _ hn) (by omega) (by omega)
    omega
  have cN := fcP M 1 1 3 (I.n / D0 / L1 + 1) 3 4 h64 le_rfl le_rfl (hM1' _ (by omega)) (by omega) (hc _ (by norm_num))
  unfold CSETALL
  omega

theorem main_cost (I : ListInstance) (d C D0 L1 n0 : ℕ) (PT : Program) (Bs N TT1 KT Y M : ℕ)
    (hM : 4096 ≤ M) (hL : 2 * zL I + 2 ≤ M)
    (hE : C * (bitSize (encList I) + 1) ^ d ≤ M) (hd : d ≤ M) (hb : bitSize (encList I) + 1 ≤ M)
    (hℓ : I.n / D0 / L1 + 1 ≤ M) (hk : 1 ≤ M) (hPT : 3 * PT.length + 40 ≤ M) (hn0 : n0 ≤ M)
    (hTT : TT1 ≤ M ^ 17 * Y) (hKT : KT ≤ M ^ 17 * Y) (hY : 1 ≤ Y) :
    proCost (encList I).length + 3 +
      CMAIN I d C D0 L1 n0 PT Bs (forCost N (Ex.v 56).size ((Ex.v 44).size + (Ex.c 0).size + (TT1 + 0 + 2)))
      + emCost 1 ≤ M ^ 19 * ((N + 1) * Y + Bs + 1) ∧
    0 + ((N * KT + (0 + Bs)) + 0) ≤ M ^ 19 * ((N + 1) * Y + Bs + 1) := by
  set G := (N + 1) * Y + Bs + 1 with hG
  have h64 : 64 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have cS := setall_cost I d C D0 L1 M hM hL hE hd hb hℓ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cTB, _⟩ := poly_costs I 1 0 0 M hM hL (by omega) (by omega) (by omega)
  have cC := ccall_le PT Bs M (Bs + 1) hPT le_rfl hM
  have hL' : (encList I).length ≤ M := by have := hL; unfold zL at this; omega
  have hpro : proCost (encList I).length ≤ 7 * M + 60 := by unfold proCost; omega
  have hem : emCost 1 = 23 := rfl
  have hout : OUTP.cost ≤ 64 := by decide
  have hF := fcL N (Ex.v 56).size ((Ex.v 44).size + (Ex.c 0).size + (TT1 + 0 + 2))
  have hsz : (Ex.v 56).size = 1 ∧ (Ex.v 44).size = 1 ∧ (Ex.c 0).size = 1 ∧ (Ex.c n0).size = 1 ∧ (Ex.v 40).size = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hF2 : (N + 1) * ((Ex.v 56).size + ((Ex.v 44).size + (Ex.c 0).size + (TT1 + 0 + 2)) + 12) ≤
      (N + 1) * (M ^ 18 * Y) := Nat.mul_le_mul_left _ (by
        rw [hsz.1, hsz.2.1, hsz.2.2.1]
        have := (show 17 + 1 = 18 from rfl) ▸ L31.pw_step M Y 17 h64
        have : M ^ 17 ≤ M ^ 17 * Y := Nat.le_mul_of_pos_right _ hY
        have : M ≤ M ^ 17 := Nat.le_self_pow (by norm_num) M
        omega)
  have e1 : (N + 1) * (M ^ 18 * Y) = M ^ 18 * ((N + 1) * Y) := by ring
  have g1 : M ^ 18 * ((N + 1) * Y) ≤ M ^ 18 * G := Nat.mul_le_mul_left _ (by omega)
  have g2 : M ^ 2 * (Bs + 1) ≤ M ^ 18 * G :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hM1 (by norm_num)) (by omega)
  have g3 : M ^ 18 ≤ M ^ 18 * G := Nat.le_mul_of_pos_right _ (by omega)
  have g4 : M ^ 10 ≤ M ^ 18 := Nat.pow_le_pow_right hM1 (by norm_num)
  have g5 : M ^ 8 ≤ M ^ 18 := Nat.pow_le_pow_right hM1 (by norm_num)
  have g6 : M ≤ M ^ 18 := Nat.le_self_pow (by norm_num) M
  have g7 : 64 * (M ^ 18 * G) ≤ M ^ 19 * G := (show 18 + 1 = 19 from rfl) ▸ L31.pw_step M G 18 h64
  have g8 : Bs + 1 ≤ M ^ 2 * (Bs + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · unfold CMAIN
    rw [hsz.2.2.2.1, hsz.2.2.2.2]
    omega
  · have k1 : N * KT ≤ N * (M ^ 17 * Y) := Nat.mul_le_mul_left _ hKT
    have k2 : N * (M ^ 17 * Y) ≤ M ^ 18 * ((N + 1) * Y) := by
      have : N * (M ^ 17 * Y) ≤ (N + 1) * (M ^ 17 * Y) := Nat.mul_le_mul_right _ (by omega)
      have : (N + 1) * (M ^ 17 * Y) ≤ (N + 1) * (M ^ 18 * Y) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hM1 (by norm_num)))
      omega
    omega

end KColoringFaster.ListBootstrap.BS
end


