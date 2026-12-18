-- Prove2me | solution 1 for BosonAntiConc.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:16:35.871189+00:00
-- url     : https://prove2.me/submissions/65ae19b3-346e-4b05-a8ae-494b3852c4f0

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_62.hex_0b.Def_BosonAntiConc_Fock
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic
import Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
import Definitions.hex_ef.hex_04.Def_BosonAntiConc_Special

set_option autoImplicit false
set_option linter.all false

open Matrix MeasureTheory Filter Topology Asymptotics

open BosonAntiConc

namespace Lemma4Aux

lemma Lop_of_succ (m k : ℕ) (X : Op m (k + 1)) :
    Lop m (DirectSum.of (fun n => Op m n) (k + 1) X) =
      DirectSum.of (fun n => Op m n) k (lowerMap m k X) := by
  unfold Lop
  rw [← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof]
  simp [DirectSum.lof_eq_of]

lemma lowerMap_diagonal (m k : ℕ) (f : Cfg m (k + 1) → ℂ) :
    lowerMap m k (Matrix.diagonal f) =
      Matrix.diagonal (fun T : Cfg m k => ∑ s : Fin m, ∑ S : Cfg m (k + 1),
        if (S : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single s 1 then
          (((S : Fin m → ℕ) s : ℕ) : ℂ) * f S else 0) := by
  ext T T'
  simp only [lowerMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply]
  rw [Matrix.diagonal_apply]
  split_ifs with hTT
  · subst hTT
    apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro S _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [annih]
    split_ifs with h
    · have hx : (0:ℝ) ≤ (((S : Fin m → ℕ) s : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [Complex.star_def, Complex.conj_ofReal]
      calc ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) * f S *
            ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ)
          = ((Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) *
              Real.sqrt (((S : Fin m → ℕ) s : ℕ) : ℝ) : ℝ) : ℂ) * f S := by
            push_cast; ring
        _ = _ := by rw [Real.mul_self_sqrt hx]; push_cast; ring
    · simp
  · apply Finset.sum_eq_zero
    intro s _
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro S _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp only [annih]
    split_ifs with h1 h2
    · exfalso
      apply hTT
      apply Subtype.ext
      exact add_right_cancel (h1.symm.trans h2)
    · simp
    · simp
    · simp


/-- coefficient of the diagonal matrix after `j` lowering steps. -/
def coef {m : ℕ} (Rv : Fin m → ℕ) (j : ℕ) (T : Fin m → ℕ) : ℕ :=
  j.factorial * ∏ i, (Rv i).choose (T i)

lemma step_nat (m : ℕ) (Rv : Fin m → ℕ) (T : Fin m → ℕ) (j : ℕ)
    (hsum : ∑ i, Rv i = j + 1 + ∑ i, T i) :
    ∑ s : Fin m, (T s + 1) * coef Rv j (T + Pi.single s 1 : Fin m → ℕ) = coef Rv (j + 1) T := by
  have key : ∀ s, (T s + 1) * ∏ i, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i) =
      (Rv s - T s) * ∏ i, (Rv i).choose (T i) := by
    intro s
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
        ← Finset.mul_prod_erase Finset.univ (fun i => (Rv i).choose (T i)) (Finset.mem_univ s)]
    have h1 : ∏ i ∈ Finset.univ.erase s, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i) =
        ∏ i ∈ Finset.univ.erase s, (Rv i).choose (T i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Finset.mem_erase] at hi
      simp [Pi.single_apply, hi.1]
    rw [h1]
    simp only [Pi.add_apply, Pi.single_eq_same]
    rw [← mul_assoc, ← mul_assoc]
    congr 1
    rw [mul_comm, Nat.choose_succ_right_eq, mul_comm]
  unfold coef
  calc ∑ s : Fin m, (T s + 1) * (j.factorial * ∏ i, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i))
      = j.factorial * ∑ s : Fin m, (T s + 1) * ∏ i, (Rv i).choose ((T + Pi.single s 1 : Fin m → ℕ) i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
    _ = j.factorial * ∑ s : Fin m, (Rv s - T s) * ∏ i, (Rv i).choose (T i) := by
        rw [Finset.sum_congr rfl (fun s _ => key s)]
    _ = j.factorial * ((∑ s : Fin m, (Rv s - T s)) * ∏ i, (Rv i).choose (T i)) := by
        rw [Finset.sum_mul]
    _ = (j + 1).factorial * ∏ i, (Rv i).choose (T i) := by
        by_cases hle : ∀ i, T i ≤ Rv i
        · rw [Finset.sum_tsub_distrib _ (fun i _ => hle i), hsum, Nat.factorial_succ]
          have : j + 1 + ∑ i, T i - ∑ i, T i = j + 1 := by omega
          rw [this]
          ring
        · push Not at hle
          obtain ⟨i, hi⟩ := hle
          have h0 : ∏ i, (Rv i).choose (T i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)
          rw [h0]
          simp

lemma fockProj_eq_diag {m n : ℕ} (R : Cfg m n) :
    fockProj R = Matrix.diagonal
      (fun T : Cfg m n => ((coef (R : Fin m → ℕ) 0 (T : Fin m → ℕ) : ℕ) : ℂ)) := by
  have hc : ∀ T : Cfg m n, ((coef (R : Fin m → ℕ) 0 (T : Fin m → ℕ) : ℕ) : ℂ) =
      if T = R then 1 else 0 := by
    intro T
    by_cases hT : T = R
    · subst hT
      simp [coef]
    · rw [if_neg hT]
      have hsumT := Finset.Nat.mem_antidiagonalTuple.mp T.2
      have hsumR := Finset.Nat.mem_antidiagonalTuple.mp R.2
      have hex : ∃ i, (R : Fin m → ℕ) i < (T : Fin m → ℕ) i := by
        by_contra hall
        push Not at hall
        have := (Finset.sum_eq_sum_iff_of_le (fun i _ => hall i)).mp (hsumT.trans hsumR.symm)
        apply hT
        apply Subtype.ext
        funext i
        exact this i (Finset.mem_univ i)
      obtain ⟨i, hi⟩ := hex
      have h0 : ∏ i, ((R : Fin m → ℕ) i).choose ((T : Fin m → ℕ) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)
      simp [coef, h0]
  ext T T'
  rw [Matrix.diagonal_apply, hc T]
  simp only [fockProj]
  by_cases hTT : T = T'
  · subst hTT
    simp
  · rw [if_neg hTT]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hTT (h1.trans h2.symm)

lemma Lpow_fock (m n : ℕ) (R : Cfg m n) :
    ∀ j k, j + k = n → ((Lop m) ^ j) (DirectSum.of (fun n => Op m n) n (fockProj R)) =
      DirectSum.of (fun n => Op m n) k (Matrix.diagonal
        (fun T : Cfg m k => ((coef (R : Fin m → ℕ) j (T : Fin m → ℕ) : ℕ) : ℂ))) := by
  intro j
  induction j with
  | zero =>
    intro k hk
    simp only [zero_add] at hk
    subst hk
    rw [pow_zero, Module.End.one_apply, fockProj_eq_diag]
  | succ j ih =>
    intro k hk
    rw [pow_succ', Module.End.mul_apply, ih (k + 1) (by omega), Lop_of_succ, lowerMap_diagonal]
    congr 2
    funext T
    have hsumR := Finset.Nat.mem_antidiagonalTuple.mp R.2
    have hsumT := Finset.Nat.mem_antidiagonalTuple.mp T.2
    have inner : ∀ s : Fin m, (∑ S : Cfg m (k + 1),
        if (S : Fin m → ℕ) = (T : Fin m → ℕ) + Pi.single s 1 then
          (((S : Fin m → ℕ) s : ℕ) : ℂ) * ((coef (R : Fin m → ℕ) j (S : Fin m → ℕ) : ℕ) : ℂ)
        else 0) = (((T : Fin m → ℕ) s + 1 : ℕ) : ℂ) *
          ((coef (R : Fin m → ℕ) j ((T : Fin m → ℕ) + Pi.single s 1) : ℕ) : ℂ) := by
      intro s
      have hmem : (T : Fin m → ℕ) + Pi.single s 1 ∈ Finset.Nat.antidiagonalTuple m (k + 1) := by
        rw [Finset.Nat.mem_antidiagonalTuple]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, hsumT]
        simp
      rw [Fintype.sum_eq_single ⟨_, hmem⟩]
      · simp
      · intro S hS
        rw [if_neg]
        intro h
        apply hS
        exact Subtype.ext h
    rw [Finset.sum_congr rfl (fun s _ => inner s)]
    have := step_nat m (R : Fin m → ℕ) (T : Fin m → ℕ) j (by rw [hsumR, hsumT]; omega)
    exact_mod_cast this

lemma lowerFrom_fock (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    lowerFrom m n k (fockProj R) = Matrix.diagonal
      (fun T : Cfg m k => ((coef (R : Fin m → ℕ) (n - k) (T : Fin m → ℕ) : ℕ) : ℂ)) := by
  unfold lowerFrom
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [DirectSum.lof_eq_of, Lpow_fock m n R (n - k) k (by omega)]
  rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.lof_self]

lemma gk_fock (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    gk m n k (fockProj R) = (((∑ T ∈ Finset.Nat.antidiagonalTuple m k,
      coef (R : Fin m → ℕ) (n - k) T * coef (R : Fin m → ℕ) (n - k) T : ℕ)) : ℂ) := by
  unfold gk
  rw [lowerFrom_fock m n k hk R, sq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  push_cast
  exact Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple m k)
    (fun T => ((coef (R : Fin m → ℕ) (n - k) T : ℕ) : ℂ) * ((coef (R : Fin m → ℕ) (n - k) T : ℕ) : ℂ))

lemma sum_reindex (m n k : ℕ) (hk : k ≤ n) (Rv : Fin m → ℕ) (hR : ∑ i, Rv i = n) :
    ∑ T ∈ Finset.Nat.antidiagonalTuple m k, (∏ i, (Rv i).choose (T i)) ^ 2 =
      ∑ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter (fun b => ∀ i, b i ≤ Rv i),
        ∏ i, (Rv i).choose (b i) ^ 2 := by
  rw [← Finset.sum_filter_of_ne (p := fun T => ∀ i, T i ≤ Rv i)]
  · apply Finset.sum_nbij' (fun T => Rv - T) (fun b => Rv - b)
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hT ⊢
      refine ⟨?_, fun i => tsub_le_self⟩
      simp only [Pi.sub_apply]
      rw [Finset.sum_tsub_distrib _ (fun i _ => hT.2 i), hR, hT.1]
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hb ⊢
      refine ⟨?_, fun i => tsub_le_self⟩
      simp only [Pi.sub_apply]
      rw [Finset.sum_tsub_distrib _ (fun i _ => hb.2 i), hR, hb.1]
      omega
    · intro T hT
      simp only [Finset.mem_coe, Finset.mem_filter] at hT
      funext i
      simp only [Pi.sub_apply]
      exact tsub_tsub_cancel_of_le (hT.2 i)
    · intro b hb
      simp only [Finset.mem_coe, Finset.mem_filter] at hb
      funext i
      simp only [Pi.sub_apply]
      exact tsub_tsub_cancel_of_le (hb.2 i)
    · intro T hT
      simp only [Finset.mem_filter] at hT
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      rw [Nat.choose_symm (hT.2 i)]
  · intro T _ hne
    by_contra hcon
    push Not at hcon
    obtain ⟨i, hi⟩ := hcon
    apply hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)]
    simp

theorem part1 (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) :
    gk m n k (fockProj R) =
      (((n - k).factorial : ℂ)) ^ 2 *
        ∑ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter
            (fun b => ∀ i, b i ≤ (R : Fin m → ℕ) i),
          ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 := by
  rw [gk_fock m n k hk R]
  have hR := Finset.Nat.mem_antidiagonalTuple.mp R.2
  have h1 : ∑ T ∈ Finset.Nat.antidiagonalTuple m k,
      coef (R : Fin m → ℕ) (n - k) T * coef (R : Fin m → ℕ) (n - k) T =
      (n - k).factorial ^ 2 * ∑ T ∈ Finset.Nat.antidiagonalTuple m k,
        (∏ i, ((R : Fin m → ℕ) i).choose (T i)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T _
    simp only [coef]
    ring
  rw [h1, sum_reindex m n k hk _ hR]
  push_cast
  rfl

lemma card_01 (m n k : ℕ) (Rv : Fin m → ℕ) (hR : ∑ i, Rv i = n) (h01 : ∀ i, Rv i ≤ 1) :
    ((Finset.Nat.antidiagonalTuple m (n - k)).filter
      (fun b => ∀ i, b i ≤ Rv i)).card = Nat.choose n (n - k) := by
  have hSc : (Finset.univ.filter (fun i => Rv i = 1)).card = n := by
    rw [← hR, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    have := h01 i
    split_ifs with h <;> omega
  calc ((Finset.Nat.antidiagonalTuple m (n - k)).filter (fun b => ∀ i, b i ≤ Rv i)).card
      = (Finset.powersetCard (n - k) (Finset.univ.filter (fun i => Rv i = 1))).card := by
        apply Finset.card_nbij' (fun b => Finset.univ.filter (fun i => b i = 1))
          (fun A => fun i => if i ∈ A then 1 else 0)
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hb
          simp only [Finset.mem_coe, Finset.mem_powersetCard]
          constructor
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            have := hb.2 i
            have := h01 i
            omega
          · rw [← hb.1, Finset.card_filter]
            apply Finset.sum_congr rfl
            intro i _
            have := hb.2 i
            have := h01 i
            split_ifs with h <;> omega
        · intro A hA
          simp only [Finset.mem_coe, Finset.mem_powersetCard] at hA
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
          constructor
          · rw [Finset.sum_boole]
            simp [hA.2]
          · intro i
            split_ifs with h
            · have := hA.1 h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
              omega
            · exact Nat.zero_le _
        · intro b hb
          simp only [Finset.mem_coe, Finset.mem_filter] at hb
          funext i
          have := hb.2 i
          have := h01 i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> omega
        · intro A _
          ext i
          simp
    _ = Nat.choose n (n - k) := by rw [Finset.card_powersetCard, hSc]

theorem part2 (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) (h01 : ∀ i, (R : Fin m → ℕ) i ≤ 1) :
    gk m n k (fockProj R) = (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ) := by
  rw [part1 m n k hk R]
  congr 1
  have hterm : ∀ b ∈ (Finset.Nat.antidiagonalTuple m (n - k)).filter
      (fun b => ∀ i, b i ≤ (R : Fin m → ℕ) i),
      ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 = 1 := by
    intro b hb
    simp only [Finset.mem_filter] at hb
    apply Finset.prod_eq_one
    intro i _
    have h1 := h01 i
    have h2 := hb.2 i
    have : Nat.choose ((R : Fin m → ℕ) i) (b i) = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
      · rw [h] at h2 ⊢
        have : b i = 0 := by omega
        rw [this]
        rfl
      · rw [h] at h2 ⊢
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h' | h' <;> rw [h'] <;> rfl
    rw [this]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [card_01 m n k (R : Fin m → ℕ) (Finset.Nat.mem_antidiagonalTuple.mp R.2) h01]

theorem part3 (m n k : ℕ) (hk : k ≤ n) (R : Cfg m n) (i : Fin m)
    (hRi : (R : Fin m → ℕ) = Pi.single i n) :
    gk m n k (fockProj R) = (((n - k).factorial : ℂ)) ^ 2 * (Nat.choose n (n - k) : ℂ) ^ 2 := by
  rw [part1 m n k hk R]
  congr 1
  have hset : (Finset.Nat.antidiagonalTuple m (n - k)).filter
      (fun b => ∀ j, b j ≤ (R : Fin m → ℕ) j) = {Pi.single i (n - k)} := by
    ext b
    simp only [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Finset.mem_singleton, hRi]
    constructor
    · rintro ⟨hsum, hle⟩
      have hb0 : ∀ j, j ≠ i → b j = 0 := by
        intro j hj
        have := hle j
        simp only [Pi.single_apply, hj, if_false] at this
        omega
      have hbi : b i = n - k := by
        rw [← hsum, Finset.sum_eq_single i (fun j _ hj => hb0 j hj) (by simp)]
      funext j
      by_cases hj : j = i
      · subst hj
        rw [hbi]
        simp
      · rw [hb0 j hj]
        simp [Pi.single_apply, hj]
    · rintro rfl
      refine ⟨?_, ?_⟩
      · simp
      · intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [Pi.single_apply, hj]
  rw [hset, Finset.sum_singleton]
  rw [Fintype.prod_eq_single i]
  · simp [hRi]
  · intro j hj
    simp [hRi, Pi.single_apply, hj]

end Lemma4Aux


namespace P9Aux

/-- Splitting a sum over `antidiagonalTuple (m+1) n` according to the first entry. -/
lemma sum_adt_succ {M : Type*} [AddCommMonoid M] (m n : ℕ) (F : (Fin (m + 1) → ℕ) → M) :
    ∑ x ∈ Finset.Nat.antidiagonalTuple (m + 1) n, F x =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ y ∈ Finset.Nat.antidiagonalTuple m p.2, F (Fin.cons p.1 y) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => Fin.cons p.1.1 p.2) (fun x _ => ⟨(x 0, n - x 0), Fin.tail x⟩)
    ?hi ?hj ?hl ?hr ?hh
  case hi =>
    rintro ⟨⟨a, b⟩, y⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at h ⊢
    rw [Fin.sum_cons, h.2, h.1]
  case hj =>
    intro x hx
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at hx ⊢
    rw [Fin.sum_univ_succ] at hx
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]
    omega
  case hl =>
    rintro ⟨⟨a, b⟩, y⟩ h
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.Nat.mem_antidiagonalTuple] at h
    simp only [Fin.cons_zero, Fin.tail_cons]
    have : n - a = b := by omega
    rw [this]
  case hr =>
    intro x hx
    simp only [Fin.cons_self_tail]
  case hh =>
    intro p hp
    rfl

/-- Upper Vandermonde: `Σ_{r+s=M} C(r,a) C(s,b) = C(M+1, a+b+1)`. -/
lemma upper_vandermonde (a : ℕ) : ∀ (M b : ℕ),
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal M, (p.1.choose a) * (p.2.choose b) =
      (M + 1).choose (a + b + 1) := by
  intro M
  induction M with
  | zero =>
    intro b
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    rcases a with _ | a <;> rcases b with _ | b
    · simp
    · rw [Nat.choose_zero_succ, mul_zero, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [Nat.choose_zero_succ, zero_mul, Nat.choose_eq_zero_of_lt (by omega)]
    · rw [Nat.choose_zero_succ, zero_mul, Nat.choose_eq_zero_of_lt (by omega)]
  | succ M ih =>
    intro b
    rw [Finset.Nat.antidiagonal_succ', Finset.sum_cons, Finset.sum_map]
    simp only [Function.Embedding.coe_prodMap, Function.Embedding.refl_apply,
      Function.Embedding.coeFn_mk, Prod.map_fst, Prod.map_snd, id]
    cases b with
    | zero =>
      simp only [Nat.choose_zero_right, mul_one]
      have := ih 0
      simp only [Nat.choose_zero_right, mul_one, add_zero] at this
      rw [this, add_zero, Nat.choose_succ_succ (M + 1) a, add_comm]
    | succ b =>
      have hpas : ∀ p : ℕ × ℕ, p.1.choose a * (Nat.succ p.2).choose (b + 1) =
          p.1.choose a * p.2.choose b + p.1.choose a * p.2.choose (b + 1) := by
        intro p
        rw [Nat.succ_eq_add_one, Nat.choose_succ_succ]
        ring
      simp only [hpas, Finset.sum_add_distrib]
      rw [ih b, ih (b + 1), Nat.choose_zero_succ, mul_zero, zero_add]
      rw [show a + (b + 1) + 1 = (a + b + 1) + 1 by ring, Nat.choose_succ_succ (M + 1) (a + b + 1)]

/-- The shift embedding `(i, j) ↦ (A + i, B + j)`. -/
def shiftEmb (A B : ℕ) : ℕ × ℕ ↪ ℕ × ℕ :=
  ⟨fun p => (A + p.1, B + p.2), by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)⟩

lemma shiftEmb_apply (A B : ℕ) (p : ℕ × ℕ) : shiftEmb A B p = (A + p.1, B + p.2) := rfl

/-- Multichoose Vandermonde: `Σ_{i+j=n} C(A+i, i) C(B+j, j) = C(A+B+1+n, n)`. -/
lemma multichoose_vandermonde (A B n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (A + p.1).choose p.1 * (B + p.2).choose p.2 =
      (A + B + 1 + n).choose n := by
  have h := upper_vandermonde A (A + B + n) B
  have hsub : (Finset.HasAntidiagonal.antidiagonal n).map (shiftEmb A B) ⊆
      Finset.HasAntidiagonal.antidiagonal (A + B + n) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [shiftEmb_apply]
    simp only
    omega
  rw [← Finset.sum_subset hsub] at h
  · rw [Finset.sum_map] at h
    simp only [shiftEmb_apply] at h
    have e1 : ∀ p : ℕ × ℕ, (A + p.1).choose A = (A + p.1).choose p.1 := fun p => by
      rw [Nat.choose_symm_add]
    have e2 : ∀ p : ℕ × ℕ, (B + p.2).choose B = (B + p.2).choose p.2 := fun p => by
      rw [Nat.choose_symm_add]
    simp only [e1, e2] at h
    rw [h, show A + B + n + 1 = (A + B + 1) + n by ring, Nat.choose_symm_add]
  · intro q hq hqn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    by_cases h1 : A ≤ q.1
    · by_cases h2 : B ≤ q.2
      · exfalso
        apply hqn
        rw [Finset.mem_map]
        refine ⟨(q.1 - A, q.2 - B), ?_, ?_⟩
        · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
        · rw [shiftEmb_apply]
          exact Prod.ext (by simp only; omega) (by simp only; omega)
      · rw [Nat.choose_eq_zero_of_lt (by omega : q.2 < B), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega : q.1 < A), zero_mul]

/-- Coefficients of `(1 - x - y)^{-(a+1)}`. -/
def Q (a u v : ℕ) : ℕ := (a + u + v).choose u * (a + v).choose v

/-- 2D convolution. -/
def conv (f g : ℕ → ℕ → ℕ) (u v : ℕ) : ℕ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v,
    f p.1 q.1 * g p.2 q.2

lemma conv_Q (a b u v : ℕ) : conv (Q a) (Q b) u v = Q (a + b + 1) u v := by
  unfold conv Q
  rw [Finset.sum_comm]
  have h1 : ∀ q : ℕ × ℕ, q ∈ Finset.HasAntidiagonal.antidiagonal v →
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u,
        (a + p.1 + q.1).choose p.1 * (a + q.1).choose q.1 *
          ((b + p.2 + q.2).choose p.2 * (b + q.2).choose q.2) =
        (a + q.1).choose q.1 * (b + q.2).choose q.2 * (a + b + 1 + u + v).choose u := by
    intro q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have := multichoose_vandermonde (a + q.1) (b + q.2) u
    have e : a + q.1 + (b + q.2) + 1 + u = a + b + 1 + u + v := by omega
    rw [e] at this
    rw [← this, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [show a + p.1 + q.1 = a + q.1 + p.1 by ring, show b + p.2 + q.2 = b + q.2 + p.2 by ring]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, multichoose_vandermonde]
  ring_nf

/-- The combinatorial sum `Σ_R Σ_b Π_i C(R_i, b_i)²`. -/
def Phi (m n k : ℕ) : ℕ :=
  ∑ R ∈ Finset.Nat.antidiagonalTuple m n, ∑ b ∈ Finset.Nat.antidiagonalTuple m k,
    ∏ i, ((R i).choose (b i)) ^ 2

/-- `w(m, J) = Σ_{|j| = J} Π_i C(2 j_i, j_i)`. -/
def wN (m J : ℕ) : ℕ :=
  ∑ j ∈ Finset.Nat.antidiagonalTuple m J, ∏ i, (2 * j i).choose (j i)

lemma Phi_succ (m n k : ℕ) :
    Phi (m + 1) n k = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k, (p.1.choose q.1) ^ 2 * Phi m p.2 q.2 := by
  unfold Phi
  rw [sum_adt_succ]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm, sum_adt_succ]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.mul_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma Phi_vanish (m n k : ℕ) (h : n < k) : Phi m n k = 0 := by
  unfold Phi
  apply Finset.sum_eq_zero
  intro R hR
  apply Finset.sum_eq_zero
  intro b hb
  rw [Finset.Nat.mem_antidiagonalTuple] at hR hb
  have : ∃ i, R i < b i := by
    by_contra hc
    push Not at hc
    have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
    omega
  obtain ⟨i, hi⟩ := this
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Nat.choose_eq_zero_of_lt hi]
  ring

lemma wN_succ (m K : ℕ) :
    wN (m + 1) K = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, (2 * p.1).choose p.1 * wN m p.2 := by
  unfold wN
  rw [sum_adt_succ]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma wN_one (J : ℕ) : wN 1 J = (2 * J).choose J := by
  unfold wN
  rw [Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton]
  simp

lemma sum_shift (A B n : ℕ) (f : ℕ × ℕ → ℕ) (hf : ∀ p : ℕ × ℕ, (p.1 < A ∨ p.2 < B) → f p = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (A + B + n), f p =
      ∑ b ∈ Finset.HasAntidiagonal.antidiagonal n, f (A + b.1, B + b.2) := by
  have hsub : (Finset.HasAntidiagonal.antidiagonal n).map (shiftEmb A B) ⊆
      Finset.HasAntidiagonal.antidiagonal (A + B + n) := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
    rw [shiftEmb_apply]
    simp only
    omega
  rw [← Finset.sum_subset hsub, Finset.sum_map]
  · rfl
  · intro q hq hqn
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    apply hf
    by_contra hc
    push Not at hc
    apply hqn
    rw [Finset.mem_map]
    refine ⟨(q.1 - A, q.2 - B), ?_, ?_⟩
    · rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    · rw [shiftEmb_apply]
      exact Prod.ext (by simp only; omega) (by simp only; omega)

lemma Phi_conv (m u v : ℕ) :
    Phi (m + 1) (u + v) u = conv (fun a b => ((a + b).choose a) ^ 2) (fun a b => Phi m (a + b) a) u v := by
  rw [Phi_succ]
  unfold conv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have := sum_shift q.1 q.2 v (fun p => (p.1.choose q.1) ^ 2 * Phi m p.2 q.2) (by
    intro p hp
    rcases hp with hp | hp
    · rw [Nat.choose_eq_zero_of_lt hp]
      ring
    · rw [Phi_vanish m p.2 q.2 hp, mul_zero])
  rw [show u + v = q.1 + q.2 + v by omega, this]

/-- The closed form of `Phi (m+1) (u+v) u`. -/
def Ecl (m u v : ℕ) : ℕ :=
  ∑ J ∈ Finset.range (u + 1), if J ≤ v then wN (m + 1) J * Q (2 * J + m) (u - J) (v - J) else 0

lemma term_id (J a b : ℕ) :
    (2 * J + a + b).choose (J + a) * (J + a).choose J * (J + b).choose J =
      (2 * J).choose J * Q (2 * J) a b := by
  unfold Q
  have h : ((2 * J + a + b).choose (J + a) * (J + a).choose J * (J + b).choose J : ℚ) =
      ((2 * J).choose J * ((2 * J + a + b).choose a * (2 * J + b).choose b) : ℚ) := by
    rw [Nat.cast_choose ℚ (show J + a ≤ 2 * J + a + b by omega),
      Nat.cast_choose ℚ (show J ≤ J + a by omega), Nat.cast_choose ℚ (show J ≤ J + b by omega),
      Nat.cast_choose ℚ (show J ≤ 2 * J by omega), Nat.cast_choose ℚ (show a ≤ 2 * J + a + b by omega),
      Nat.cast_choose ℚ (show b ≤ 2 * J + b by omega)]
    rw [show 2 * J + a + b - (J + a) = J + b by omega, show J + a - J = a by omega,
      show J + b - J = b by omega, show 2 * J - J = J by omega,
      show 2 * J + a + b - a = 2 * J + b by omega, show 2 * J + b - b = 2 * J by omega]
    field_simp
  exact_mod_cast h

lemma vandermonde_sq (u v : ℕ) :
    (u + v).choose u = ∑ J ∈ Finset.range (u + 1), u.choose J * v.choose J := by
  rw [Nat.add_choose_eq]
  have h1 : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal u, u.choose ij.1 * v.choose ij.2 =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal u, u.choose ij.2 * v.choose ij.2 := by
    apply Finset.sum_congr rfl
    intro ij hij
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [Nat.choose_symm_of_eq_add hij.symm]
  rw [h1, ← Finset.Nat.sum_antidiagonal_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

lemma base_case (u v : ℕ) : ((u + v).choose u) ^ 2 = Ecl 0 u v := by
  unfold Ecl
  have hV := vandermonde_sq u v
  rw [sq]
  nth_rw 2 [hV]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.mem_range] at hJ
  by_cases hJv : J ≤ v
  · rw [if_pos hJv, wN_one, add_zero]
    have := term_id J (u - J) (v - J)
    rw [show 2 * J + (u - J) + (v - J) = u + v by omega, show J + (u - J) = u by omega,
      show J + (v - J) = v by omega] at this
    rw [← this]
    ring
  · rw [if_neg hJv, Nat.choose_eq_zero_of_lt (by omega : v < J), mul_zero, mul_zero]

lemma shift1 (i J u : ℕ) (g : ℕ → ℕ → ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u,
      (if i ≤ p.1 ∧ J ≤ p.2 then g (p.1 - i) (p.2 - J) else 0) =
      if i + J ≤ u then ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (u - (i + J)), g p.1 p.2 else 0 := by
  by_cases h : i + J ≤ u
  · rw [if_pos h]
    obtain ⟨n, rfl⟩ : ∃ n, u = i + J + n := ⟨u - (i + J), by omega⟩
    rw [sum_shift i J n (fun p => if i ≤ p.1 ∧ J ≤ p.2 then g (p.1 - i) (p.2 - J) else 0) (by
      intro p hp
      rw [if_neg (by omega)])]
    rw [show i + J + n - (i + J) = n by omega]
    apply Finset.sum_congr rfl
    intro b _
    simp only
    rw [if_pos (by omega), show i + b.1 - i = b.1 by omega, show J + b.2 - J = b.2 by omega]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [if_neg (by omega)]

lemma Ecl_ext (m a b D : ℕ) (hD : a ≤ D) :
    Ecl m a b = ∑ J ∈ Finset.range (D + 1),
      (if J ≤ a ∧ J ≤ b then wN (m + 1) J * Q (2 * J + m) (a - J) (b - J) else 0) := by
  unfold Ecl
  rw [← Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ D + 1))]
  · apply Finset.sum_congr rfl
    intro J hJ
    rw [Finset.mem_range] at hJ
    by_cases hJb : J ≤ b
    · rw [if_pos hJb, if_pos ⟨by omega, hJb⟩]
    · rw [if_neg hJb, if_neg (by omega)]
  · intro J _ hJ
    rw [Finset.mem_range] at hJ
    rw [if_neg (by omega)]

lemma regroup (u : ℕ) (F : ℕ → ℕ → ℕ) :
    ∑ i ∈ Finset.range (u + 1), ∑ J ∈ Finset.range (u + 1), (if i + J ≤ u then F i J else 0) =
      ∑ K ∈ Finset.range (u + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K, F x.1 x.2 := by
  rw [← Finset.sum_product' (f := fun i J => if i + J ≤ u then F i J else 0)]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_congr
    · ext x
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
        Finset.HasAntidiagonal.mem_antidiagonal]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨x.1 + x.2, by omega, rfl⟩
      · rintro ⟨K, hK, hx⟩
        omega
    · intro x _
      rfl
  · intro K _ K' _ hKK'
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hx'
    omega

lemma step (m u v : ℕ) : conv (Ecl 0) (Ecl m) u v = Ecl (m + 1) u v := by
  unfold conv
  -- extend the ranges
  have hA : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal u, ∀ q ∈ Finset.HasAntidiagonal.antidiagonal v,
      Ecl 0 p.1 q.1 * Ecl m p.2 q.2 =
        ∑ i ∈ Finset.range (u + 1), ∑ J ∈ Finset.range (u + 1),
          (if i ≤ p.1 ∧ J ≤ p.2 then
            (if i ≤ q.1 ∧ J ≤ q.2 then
              (2 * i).choose i * wN (m + 1) J *
                (Q (2 * i) (p.1 - i) (q.1 - i) * Q (2 * J + m) (p.2 - J) (q.2 - J)) else 0) else 0) := by
    intro p hp q hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [Ecl_ext 0 p.1 q.1 u (by omega), Ecl_ext m p.2 q.2 u (by omega), Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro J _
    rw [wN_one, add_zero]
    by_cases h1 : i ≤ p.1 <;> by_cases h2 : i ≤ q.1 <;> by_cases h3 : J ≤ p.2 <;>
      by_cases h4 : J ≤ q.2 <;> simp [h1, h2, h3, h4] <;> ring
  rw [Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun q hq => hA p hp q hq))]
  -- swap the order of summation
  have hswap : ∀ (G : ℕ × ℕ → ℕ × ℕ → ℕ → ℕ → ℕ),
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v,
        ∑ i ∈ Finset.range (u + 1), ∑ J ∈ Finset.range (u + 1), G p q i J =
      ∑ i ∈ Finset.range (u + 1), ∑ J ∈ Finset.range (u + 1),
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v,
          G p q i J := by
    intro G
    calc _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u, ∑ i ∈ Finset.range (u + 1),
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v, ∑ J ∈ Finset.range (u + 1), G p q i J := by
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
      _ = ∑ i ∈ Finset.range (u + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u,
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v, ∑ J ∈ Finset.range (u + 1), G p q i J := by
          rw [Finset.sum_comm]
      _ = ∑ i ∈ Finset.range (u + 1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u,
          ∑ J ∈ Finset.range (u + 1), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v, G p q i J := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
  rw [hswap]
  -- evaluate the inner double sum
  have hinner : ∀ i J : ℕ,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal u, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v,
        (if i ≤ p.1 ∧ J ≤ p.2 then
          (if i ≤ q.1 ∧ J ≤ q.2 then
            (2 * i).choose i * wN (m + 1) J *
              (Q (2 * i) (p.1 - i) (q.1 - i) * Q (2 * J + m) (p.2 - J) (q.2 - J)) else 0) else 0) =
      if i + J ≤ u then
        (if i + J ≤ v then (2 * i).choose i * wN (m + 1) J *
          Q (2 * (i + J) + (m + 1)) (u - (i + J)) (v - (i + J)) else 0) else 0 := by
    intro i J
    have h1 : ∀ p : ℕ × ℕ,
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal v,
          (if i ≤ p.1 ∧ J ≤ p.2 then
            (if i ≤ q.1 ∧ J ≤ q.2 then
              (2 * i).choose i * wN (m + 1) J *
                (Q (2 * i) (p.1 - i) (q.1 - i) * Q (2 * J + m) (p.2 - J) (q.2 - J)) else 0) else 0) =
        if i ≤ p.1 ∧ J ≤ p.2 then
          (fun a b => if i + J ≤ v then ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (v - (i + J)),
            (2 * i).choose i * wN (m + 1) J * (Q (2 * i) a q.1 * Q (2 * J + m) b q.2) else 0)
            (p.1 - i) (p.2 - J) else 0 := by
      intro p
      by_cases hp : i ≤ p.1 ∧ J ≤ p.2
      · rw [if_pos hp]
        simp only [if_pos hp]
        exact shift1 i J v (fun a b => (2 * i).choose i * wN (m + 1) J *
          (Q (2 * i) (p.1 - i) a * Q (2 * J + m) (p.2 - J) b))
      · rw [if_neg hp]
        simp only [if_neg hp, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun p _ => h1 p), shift1 i J u (fun a b => if i + J ≤ v then
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (v - (i + J)),
        (2 * i).choose i * wN (m + 1) J * (Q (2 * i) a q.1 * Q (2 * J + m) b q.2) else 0)]
    by_cases hu : i + J ≤ u
    · rw [if_pos hu, if_pos hu]
      by_cases hv : i + J ≤ v
      · simp only [if_pos hv]
        have := conv_Q (2 * i) (2 * J + m) (u - (i + J)) (v - (i + J))
        unfold conv at this
        rw [show 2 * i + (2 * J + m) + 1 = 2 * (i + J) + (m + 1) by ring] at this
        rw [← this, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
      · simp only [if_neg hv, Finset.sum_const_zero]
    · rw [if_neg hu, if_neg hu]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun J _ => hinner i J))]
  rw [regroup u (fun i J => if i + J ≤ v then (2 * i).choose i * wN (m + 1) J *
    Q (2 * (i + J) + (m + 1)) (u - (i + J)) (v - (i + J)) else 0)]
  unfold Ecl
  apply Finset.sum_congr rfl
  intro K _
  rw [wN_succ]
  by_cases hK : K ≤ v
  · rw [if_pos hK, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hx, if_pos hK]
  · rw [if_neg hK]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hx, if_neg hK]

lemma Phi_one (n k : ℕ) : Phi 1 n k = (n.choose k) ^ 2 := by
  unfold Phi
  rw [Finset.Nat.antidiagonalTuple_one, Finset.Nat.antidiagonalTuple_one, Finset.sum_singleton,
    Finset.sum_singleton, Fin.prod_univ_one]
  rfl

theorem Phi_closed (m u v : ℕ) : Phi (m + 1) (u + v) u = Ecl m u v := by
  induction m generalizing u v with
  | zero => rw [Phi_one, base_case]
  | succ m ih =>
    rw [Phi_conv (m + 1)]
    have h1 : (fun a b => ((a + b).choose a) ^ 2) = Ecl 0 := by
      funext a b
      exact base_case a b
    have h2 : (fun a b => Phi (m + 1) (a + b) a) = Ecl m := by
      funext a b
      exact ih a b
    rw [h1, h2, step]

/-! ### Real-number evaluation -/

open BosonAntiConc

lemma poch_zero' (x : ℝ) : poch x 0 = 1 := by simp [poch]

lemma poch_succ' (x : ℝ) (p : ℕ) : poch x (p + 1) = poch x p * (x + p) := by
  unfold poch
  rw [ascPochhammer_succ_eval]

lemma poch_pos (x : ℝ) (hx : 0 < x) (p : ℕ) : 0 < poch x p := by
  induction p with
  | zero => rw [poch_zero']; norm_num
  | succ p ih =>
    rw [poch_succ']
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    positivity

/-- Rising Vandermonde. -/
lemma rising_vandermonde (a b : ℝ) (K : ℕ) :
    poch (a + b) K = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal K,
      (K.choose x.1 : ℝ) * (poch a x.1 * poch b x.2) := by
  induction K with
  | zero => simp [poch_zero']
  | succ K ih =>
    rw [Finset.sum_antidiagonal_choose_succ_mul (fun i j => poch a i * poch b j) K, poch_succ', ih,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [poch_succ', poch_succ', Nat.choose_symm_of_eq_add hx.symm]
    have hx' : ((x.1 : ℝ) + x.2) = K := by exact_mod_cast hx
    rw [← Nat.choose_symm_of_eq_add hx.symm]
    have : (K : ℝ) = x.1 + x.2 := hx'.symm
    rw [this]
    push_cast
    ring

lemma centralBinom_real (i : ℕ) : ((2 * i).choose i : ℝ) = 4 ^ i * poch (1 / 2) i / i.factorial := by
  induction i with
  | zero => simp [poch_zero']
  | succ i ih =>
    have h := Nat.succ_mul_centralBinom_succ i
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    have h' : ((i + 1 : ℕ) : ℝ) * ((2 * (i + 1)).choose (i + 1) : ℝ) =
        2 * (2 * i + 1) * ((2 * i).choose i : ℝ) := by exact_mod_cast h
    have hpos : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have e : ((2 * (i + 1)).choose (i + 1) : ℝ) = 2 * (2 * i + 1) * ((2 * i).choose i : ℝ) / ((i + 1 : ℕ) : ℝ) := by
      field_simp
      linarith
    rw [e, ih, poch_succ', Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma duplication (m J : ℕ) :
    ((2 * J + m).factorial : ℝ) =
      m.factorial * 4 ^ J * poch (((m : ℝ) + 1) / 2) J * poch (((m : ℝ) + 2) / 2) J := by
  induction J with
  | zero => simp [poch_zero']
  | succ J ih =>
    rw [show 2 * (J + 1) + m = (2 * J + m) + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    rw [ih, poch_succ', poch_succ']
    ring

lemma wN_zero (J : ℕ) : wN 0 J = if J = 0 then 1 else 0 := by
  unfold wN
  cases J with
  | zero => simp [Finset.Nat.antidiagonalTuple_zero_zero]
  | succ J => simp [Finset.Nat.antidiagonalTuple_zero_succ]

lemma wN_real (M J : ℕ) : (wN M J : ℝ) = 4 ^ J * poch ((M : ℝ) / 2) J / J.factorial := by
  induction M generalizing J with
  | zero =>
    rw [wN_zero]
    cases J with
    | zero => simp [poch_zero']
    | succ J =>
      simp only [Nat.succ_ne_zero, if_false, Nat.cast_zero, CharP.cast_eq_zero, zero_div]
      rw [show (J + 1 : ℕ) = J + 1 from rfl]
      have : poch 0 (J + 1) = 0 := by
        unfold poch
        rw [ascPochhammer_eval_zero]
        simp
      rw [this]
      simp
  | succ M ih =>
    rw [wN_succ]
    push_cast
    simp_rw [centralBinom_real, ih]
    have hrv := rising_vandermonde (1 / 2) ((M : ℝ) / 2) J
    rw [show (1 / 2 : ℝ) + (M : ℝ) / 2 = ((M : ℝ) + 1) / 2 by ring] at hrv
    rw [hrv, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, pow_add, Nat.cast_choose ℝ (show x.1 ≤ x.1 + x.2 by omega),
      show x.1 + x.2 - x.1 = x.2 by omega]
    have h1 : ((x.1 + x.2).factorial : ℝ) ≠ 0 := by positivity
    have h2 : (x.1.factorial : ℝ) ≠ 0 := by positivity
    have h3 : (x.2.factorial : ℝ) ≠ 0 := by positivity
    field_simp

lemma chu (k N : ℕ) (c : ℝ) :
    poch (N + c) k = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
      (k.choose x.1 : ℝ) * ((N.descFactorial x.1 : ℝ) * poch (c + x.1) x.2) := by
  have h := Ring.descPochhammer_smeval_add (R := ℝ) (r := (N : ℝ)) (s := c + k - 1) k (Commute.all _ _)
  rw [Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rw [show (N : ℝ) + (c + k - 1) - k + 1 = N + c by ring] at h
  unfold poch
  rw [h]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [Polynomial.descPochhammer_smeval_eq_descFactorial, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  congr 2
  have : (k : ℝ) = x.1 + x.2 := by exact_mod_cast hx.symm
  rw [this]
  ring

lemma poch_add (x : ℝ) (n k : ℕ) : poch x (n + k) = poch x n * poch (x + n) k := by
  induction k with
  | zero => simp [poch_zero']
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by ring, poch_succ', ih, poch_succ']
    push_cast
    ring

lemma Q_real (a x y : ℕ) : (Q a x y : ℝ) = (a + x + y).factorial / (a.factorial * x.factorial * y.factorial) := by
  unfold Q
  push_cast
  rw [Nat.cast_choose ℝ (show x ≤ a + x + y by omega), Nat.cast_choose ℝ (show y ≤ a + y by omega),
    show a + x + y - x = a + y by omega, show a + y - y = a by omega]
  have h1 : ((a + y).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (x.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (y.factorial : ℝ) ≠ 0 := by positivity
  have h4 : (a.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma Ecl_real (m u v : ℕ) :
    (Ecl m u v : ℝ) = (u + v + m).factorial / (m.factorial * u.factorial * v.factorial) *
      poch (v + ((m : ℝ) + 2) / 2) u / poch (((m : ℝ) + 2) / 2) u := by
  set c : ℝ := ((m : ℝ) + 2) / 2 with hc
  have hcpos : 0 < c := by rw [hc]; positivity
  have hpu : poch c u ≠ 0 := (poch_pos c hcpos u).ne'
  rw [chu u v c, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (u.choose i : ℝ) *
    ((v.descFactorial i : ℝ) * poch (c + i) j))]
  unfold Ecl
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.mem_range] at hJ
  by_cases hJv : J ≤ v
  · rw [if_pos hJv]
    push_cast
    rw [wN_real, Q_real]
    rw [show 2 * J + m + (u - J) + (v - J) = u + v + m by omega]
    have hdup := duplication m J
    have hpJ : poch c J ≠ 0 := (poch_pos c hcpos J).ne'
    have hsplit : poch c u = poch c J * poch (c + J) (u - J) := by
      rw [← poch_add, show J + (u - J) = u by omega]
    have hpJu : poch (c + J) (u - J) ≠ 0 := (poch_pos (c + J) (by positivity) (u - J)).ne'
    have hp1 : poch (((m : ℝ) + 1) / 2) J ≠ 0 := (poch_pos _ (by positivity) J).ne'
    rw [show (((m + 1 : ℕ) : ℝ) / 2) = ((m : ℝ) + 1) / 2 by push_cast; ring]
    rw [Nat.cast_choose ℝ (show J ≤ u by omega)]
    have hdesc : ((v.descFactorial J : ℕ) : ℝ) = v.factorial / (v - J).factorial := by
      have := Nat.factorial_mul_descFactorial hJv
      have h' : ((v - J).factorial : ℝ) * (v.descFactorial J : ℝ) = v.factorial := by exact_mod_cast this
      have hne : ((v - J).factorial : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    rw [hdesc, hsplit, hdup, ← hc]
    have e1 : ((2 * J + m).factorial : ℝ) ≠ 0 := by positivity
    have f1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have f2 : (u.factorial : ℝ) ≠ 0 := by positivity
    have f3 : (v.factorial : ℝ) ≠ 0 := by positivity
    have f4 : (J.factorial : ℝ) ≠ 0 := by positivity
    have f5 : ((u - J).factorial : ℝ) ≠ 0 := by positivity
    have f6 : ((v - J).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [if_neg hJv, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

end P9Aux


theorem solution (m n k : ℕ) (hk : k ≤ n) :
    ∑ R : Cfg m n, gk m n (n - k) (fockProj R) =
      (((Fintype.card (Cfg m n) : ℝ) * (n.factorial : ℝ) * (k.factorial : ℝ) /
          ((n - k).factorial : ℝ) *
          poch ((n : ℝ) - k + ((m : ℝ) + 1) / 2) k / poch (((m : ℝ) + 1) / 2) k : ℝ) : ℂ) := by

  -- Step 1: rewrite with Lemma 4
  have hgk : ∀ R : Cfg m n, gk m n (n - k) (fockProj R) =
      ((k.factorial : ℂ)) ^ 2 * ∑ b ∈ Finset.Nat.antidiagonalTuple m k,
        ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 := by
    intro R
    rw [Lemma4Aux.part1 m n (n - k) (by omega) R, show n - (n - k) = k by omega]
    congr 1
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    split_ifs with h
    · rfl
    · push Not at h
      obtain ⟨i, hi⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [Nat.choose_eq_zero_of_lt hi]
      simp
  simp_rw [hgk]
  rw [← Finset.mul_sum]
  have hPhi : ∑ R : Cfg m n, ∑ b ∈ Finset.Nat.antidiagonalTuple m k,
      ∏ i, ((Nat.choose ((R : Fin m → ℕ) i) (b i) : ℂ)) ^ 2 = ((P9Aux.Phi m n k : ℕ) : ℂ) := by
    unfold P9Aux.Phi
    rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple m n)
      (fun R => ∑ b ∈ Finset.Nat.antidiagonalTuple m k, ∏ i, ((Nat.choose (R i) (b i) : ℂ)) ^ 2)]
    push_cast
    rfl
  rw [hPhi]
  have hcard : Fintype.card (Cfg m n) = (Finset.Nat.antidiagonalTuple m n).card := Fintype.card_coe _
  rw [hcard]
  -- Step 2: the real identity
  obtain ⟨N, rfl⟩ : ∃ N, n = k + N := ⟨n - k, by omega⟩
  rw [show k + N - k = N by omega]
  cases m with
  | zero =>
    by_cases hn : k + N = 0
    · have hk0 : k = 0 := by omega
      have hN0 : N = 0 := by omega
      subst hk0; subst hN0
      simp [P9Aux.Phi, Finset.Nat.antidiagonalTuple_zero_zero, poch]
    · obtain ⟨n', hn'⟩ : ∃ n', k + N = n' + 1 := ⟨k + N - 1, by omega⟩
      have hPhi0 : P9Aux.Phi 0 (k + N) k = 0 := by
        unfold P9Aux.Phi
        rw [hn', Finset.Nat.antidiagonalTuple_zero_succ, Finset.sum_empty]
      rw [hPhi0, hn', Finset.Nat.antidiagonalTuple_zero_succ]
      simp
  | succ m' =>
    have h1 : P9Aux.Phi (m' + 1) (k + N) k = P9Aux.Ecl m' k N := P9Aux.Phi_closed m' k N
    have h2 : (Finset.Nat.antidiagonalTuple (m' + 1) (k + N)).card = P9Aux.Ecl m' 0 (k + N) := by
      rw [← P9Aux.Phi_closed m' 0 (k + N), zero_add]
      unfold P9Aux.Phi
      rw [Finset.card_eq_sum_ones]
      apply Finset.sum_congr rfl
      intro R _
      rw [Finset.Nat.antidiagonalTuple_zero_right, Finset.sum_singleton]
      simp
    rw [h1, h2]
    have e1 := P9Aux.Ecl_real m' k N
    have e2 := P9Aux.Ecl_real m' 0 (k + N)
    have hc : (((m' + 1 : ℕ) : ℝ) + 1) / 2 = ((m' : ℝ) + 2) / 2 := by push_cast; ring
    have hNk : ((k + N : ℕ) : ℝ) - k = N := by push_cast; ring
    rw [hc, hNk]
    have hcpos : 0 < ((m' : ℝ) + 2) / 2 := by positivity
    have hQ : poch (((m' : ℝ) + 2) / 2) k ≠ 0 := (P9Aux.poch_pos _ hcpos k).ne'
    have hreal : ((k.factorial : ℝ)) ^ 2 * (P9Aux.Ecl m' k N : ℝ) =
        (P9Aux.Ecl m' 0 (k + N) : ℝ) * ((k + N).factorial : ℝ) * (k.factorial : ℝ) / (N.factorial : ℝ) *
          poch ((N : ℝ) + ((m' : ℝ) + 2) / 2) k / poch (((m' : ℝ) + 2) / 2) k := by
      rw [e1, e2, P9Aux.poch_zero', P9Aux.poch_zero', zero_add, Nat.factorial_zero]
      push_cast
      have f1 : ((k.factorial : ℝ)) ≠ 0 := by positivity
      have f2 : ((N.factorial : ℝ)) ≠ 0 := by positivity
      have f3 : ((m'.factorial : ℝ)) ≠ 0 := by positivity
      have f4 : (((k + N).factorial : ℝ)) ≠ 0 := by positivity
      field_simp
    rw [← hreal]
    push_cast
    ring
