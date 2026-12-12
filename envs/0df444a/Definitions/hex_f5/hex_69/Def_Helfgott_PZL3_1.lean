-- Prove2me | Definitions.hex_f5.hex_69.Def_Helfgott_PZL3_1
-- name    : Helfgott_PZL3_1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T08:23:39.458107+00:00
-- url     : https://prove2.me/theorems/f5695a1e-efd7-5ea7-91ae-8cb207a659b8
-- title:
--   Helfgott_PZL3_1 PsiFinite certificate chunk
-- statement:
--   Kernel-checked numeric certificate chunk of the PsiFinite psi(x) finite bound.
-- source:
--   RSBounds/PsiFinite (Ramaré Acta Arith. 159 (2013) eq. 3.2), split into chunks

import Mathlib
import Definitions.hex_1b.hex_1a.Def_Helfgott_PZL1_1
import Definitions.hex_90.hex_ee.Def_Helfgott_PZL2_1
import Definitions.hex_6b.hex_74.Def_Helfgott_PZL2_319
set_option maxHeartbeats 800000
set_option maxRecDepth 200000

/- === RSBounds.PsiFinite.Block === -/

/-!
# One block of the walk

`Encl A s` says that `s` encloses `D ψ(A)` and `D log A`. `blockStep_sound`:
if `blockStep num den A h c ppLo ppHi s = some s'`, `Encl A s` holds, `c` is the
number of primes in `(A, A+h]` and `ppLo ≤ D Σ Λ(m) ≤ ppHi` over the proper prime
powers `m` there, then `Encl (A+h) s'` holds and
`|ψ x - x| ≤ (num/den) √x` on `[A, A+h]`.
-/

namespace PsiFinite

open Real Finset
open scoped ArithmeticFunction.vonMangoldt

/-- `s` encloses `D ψ(A)` and `D log A`. -/
def Encl (A : ℕ) (s : St) : Prop :=
  (s.plo : ℝ) ≤ D * Chebyshev.psi A ∧ D * Chebyshev.psi A ≤ s.phi ∧
    (s.llo : ℝ) ≤ D * Real.log A ∧ D * Real.log A ≤ s.lhi

theorem psi_natCast (n : ℕ) : Chebyshev.psi n = ∑ m ∈ Ioc 0 n, (Λ m : ℝ) := by
  simp [Chebyshev.psi]

theorem psi_add_nat (A n : ℕ) :
    Chebyshev.psi ((A + n : ℕ) : ℝ) = Chebyshev.psi A + ∑ m ∈ Ioc A (A + n), (Λ m : ℝ) := by
  rw [psi_natCast, psi_natCast, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le A) (Nat.le_add_right A n)]

/-- `Λ` splits into its prime part and its proper-prime-power part. -/
theorem vonMangoldt_split (m : ℕ) :
    (Λ m : ℝ) = (if m.Prime then Real.log m else 0) +
      (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0) := by
  by_cases hp : m.Prime
  · simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  · by_cases hpp : IsPrimePow m
    · simp [hp, hpp]
    · simp [hp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

/-- The prime part of a block of even left end, as a sum over the odd numbers. -/
theorem prime_part_block (A : ℕ) (hA : Even A) (hA2 : 2 ≤ A) : ∀ W : ℕ,
    ∑ m ∈ Ioc A (A + 2 * W), (if m.Prime then Real.log m else 0) =
      ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) := by
  intro W
  induction W with
  | zero => simp
  | succ W ih =>
    rw [show A + 2 * (W + 1) = (A + 2 * W + 1) + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
      Finset.sum_Ioc_succ_top (by omega), ih, Finset.sum_range_succ]
    have hev : ¬ (A + 2 * W + 1 + 1).Prime := by
      intro hp
      rcases hp.eq_two_or_odd with h | h
      · omega
      · obtain ⟨k, hk⟩ := hA; omega
    rw [if_neg hev, add_zero, show A + 2 * W + 1 = A + 1 + 2 * W by ring]

theorem prime_part_bounds (A W : ℕ) (hA : 1 ≤ A) :
    (∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0)) * Real.log A ≤
      ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) ∧
    ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0) ≤
      (∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0)) * Real.log (A + 2 * W) := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  rw [Finset.sum_mul, Finset.sum_mul]
  constructor
  · apply Finset.sum_le_sum; intro j hj
    split_ifs
    · rw [one_mul]; apply Real.log_le_log hA0; push_cast; linarith
    · simp
  · apply Finset.sum_le_sum; intro j hj
    have hj' := Finset.mem_range.mp hj
    split_ifs
    · rw [one_mul]; apply Real.log_le_log (by positivity); push_cast
      have : (j : ℝ) + 1 ≤ W := by exact_mod_cast hj'
      linarith
    · simp

/-- The guard is the integer form of `SignedEndpointSafe`. -/
theorem guardUp_safe {num den point up : ℕ} (h : guardUp num den point up = true) :
    TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((up : ℤ) - (point : ℤ) * D) := by
  unfold guardUp at h
  unfold TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
  rcases Bool.or_eq_true_iff.mp h with h | h
  · left; have := Nat.le_of_ble_eq_true h; omega
  · by_cases hle : up ≤ point * D
    · left; omega
    · right
      have h' := Nat.le_of_ble_eq_true h
      have habs : ((up : ℤ) - (point : ℤ) * D).natAbs = up - point * D := by omega
      rw [habs]
      calc (up - point * D) ^ 2 * den ^ 2 = (up - point * D) * (up - point * D) * (den * den) := by ring
        _ ≤ num * num * point * (D * D) := h'
        _ = num ^ 2 * point * D ^ 2 := by ring

theorem guardLow_safe {num den point low : ℕ} (h : guardLow num den point low = true) :
    TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe point D num den ((point : ℤ) * D - low) := by
  unfold guardLow at h
  unfold TernaryGoldbach.RSBounds.PsiSieveEndpointReduction.SignedEndpointSafe
  rcases Bool.or_eq_true_iff.mp h with h | h
  · left; have := Nat.le_of_ble_eq_true h; omega
  · by_cases hle : point * D ≤ low
    · left; omega
    · right
      have h' := Nat.le_of_ble_eq_true h
      have habs : ((point : ℤ) * D - low).natAbs = point * D - low := by omega
      rw [habs]
      calc (point * D - low) ^ 2 * den ^ 2 = (point * D - low) * (point * D - low) * (den * den) := by
            ring
        _ ≤ num * num * point * (D * D) := h'
        _ = num ^ 2 * point * D ^ 2 := by ring

/-- Soundness of one block. -/
theorem blockStep_sound {num den A W c ppLo ppHi : ℕ} {s s' : St}
    (hnum : 0 < num) (hden : 0 < den) (hA : Even A) (hA2 : 2 ≤ A) (hW : 1 ≤ W)
    (hstep : blockStep num den A (2 * W) c ppLo ppHi s = some s') (hs : Encl A s)
    (hc : (c : ℝ) = ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then (1 : ℝ) else 0))
    (hppLo : (ppLo : ℝ) ≤ D * ∑ m ∈ Ioc A (A + 2 * W),
      (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0))
    (hppHi : D * ∑ m ∈ Ioc A (A + 2 * W),
      (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0) ≤ ppHi) :
    Encl (A + 2 * W) s' ∧ ∀ x : ℝ, (A : ℝ) ≤ x → x ≤ ((A + 2 * W : ℕ) : ℝ) →
      |Chebyshev.psi x - x| ≤ ((num : ℝ) / den) * Real.sqrt x := by
  unfold blockStep at hstep
  simp only at hstep
  set lhi' := s.lhi + logIncHi A (2 * W)
  set plo' := s.plo + c * s.llo + ppLo
  set phi' := s.phi + c * lhi' + ppHi
  cases hg : (guardUp num den A phi' && guardLow num den (A + 2 * W) s.plo) with
  | false => rw [hg] at hstep; simp at hstep
  | true =>
  rw [hg] at hstep
  simp only [Bool.cond_true, Option.some.injEq] at hstep
  subst hstep
  obtain ⟨hgu, hgl⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hA1 : 1 ≤ A := by omega
  obtain ⟨li1, li2⟩ := logInc_bounds (h := 2 * W) hA1 (by omega)
  have hD := D_pos
  set PP := ∑ m ∈ Ioc A (A + 2 * W), (if IsPrimePow m ∧ ¬ m.Prime then (Λ m : ℝ) else 0)
  set PR := ∑ j ∈ range W, (if (A + 1 + 2 * j).Prime then Real.log ((A + 1 + 2 * j : ℕ) : ℝ) else 0)
  have hpsi : Chebyshev.psi ((A + 2 * W : ℕ) : ℝ) = Chebyshev.psi A + PR + PP := by
    rw [psi_add_nat]
    have : ∑ m ∈ Ioc A (A + 2 * W), (Λ m : ℝ) =
        ∑ m ∈ Ioc A (A + 2 * W), (if m.Prime then Real.log m else 0) + PP := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ => vonMangoldt_split m
    rw [this, prime_part_block A hA hA2 W]; ring
  obtain ⟨pb1, pb2⟩ := prime_part_bounds A W hA1
  rw [← hc] at pb1 pb2
  have hcast : ((A + 2 * W : ℕ) : ℝ) = (A : ℝ) + ((2 * W : ℕ) : ℝ) := by push_cast; ring
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hlogA : Real.log ((A + 2 * W : ℕ) : ℝ) = Real.log A + (Real.log (A + ((2 * W : ℕ) : ℝ)) -
      Real.log A) := by rw [hcast]; ring
  -- the new enclosures
  have hPlo : (plo' : ℝ) ≤ D * Chebyshev.psi ((A + 2 * W : ℕ) : ℝ) := by
    rw [hpsi]
    have : (c : ℝ) * s.llo ≤ D * PR := by
      calc (c : ℝ) * s.llo ≤ c * (D * Real.log A) := mul_le_mul_of_nonneg_left h3 hc0
        _ = D * (c * Real.log A) := by ring
        _ ≤ D * PR := mul_le_mul_of_nonneg_left pb1 hD.le
    simp only [plo']; push_cast; nlinarith
  have hPhi : D * Chebyshev.psi ((A + 2 * W : ℕ) : ℝ) ≤ phi' := by
    rw [hpsi]
    have hl : D * Real.log ((A + 2 * W : ℕ) : ℝ) ≤ lhi' := by
      rw [hlogA]; simp only [lhi']; push_cast; push_cast at li2; linarith
    have : D * PR ≤ (c : ℝ) * lhi' := by
      calc D * PR ≤ D * (c * Real.log (A + 2 * W)) := mul_le_mul_of_nonneg_left pb2 hD.le
        _ = c * (D * Real.log ((A + 2 * W : ℕ) : ℝ)) := by push_cast; ring
        _ ≤ c * lhi' := mul_le_mul_of_nonneg_left hl hc0
    simp only [phi']; push_cast; nlinarith
  refine ⟨⟨hPlo, hPhi, ?_, ?_⟩, ?_⟩
  · show ((s.llo + logIncLo A (2 * W) : ℕ) : ℝ) ≤ _
    rw [hlogA]; push_cast; push_cast at li1; linarith
  · show _ ≤ ((s.lhi + logIncHi A (2 * W) : ℕ) : ℝ)
    rw [hlogA]; push_cast; push_cast at li2; linarith
  · intro x hx1 hx2
    have hDn : 0 < D := by norm_num [D]
    refine TernaryGoldbach.RSBounds.PsiSieveBlockReduction.psi_block_abs_le_of_guards (lowerAtA := s.plo) (upperAtB := phi')
      (by omega) hDn hnum hden hx1 hx2 ?_ ?_ (guardUp_safe hgu) (guardLow_safe hgl)
    · rw [div_le_iff₀ hD]; linarith
    · rw [le_div_iff₀ hD]; linarith

end PsiFinite


/- === RSBounds.PsiFinite.Pows === -/

/-!
# Prime-power enumeration

`powsK_spec` describes the pairs `(d^i, i)` that `powsK` puts in front of a
list, and `sieveK_snd_spec` the whole list collected by `sieveK`: its entries
are exactly the pairs `(d^i, i)`, `i ≥ 2`, `lo ≤ d^i ≤ top`, for the traversed
base primes `d` (and whatever was there at the start), with pairwise distinct
first components when the base list consists of distinct primes.
-/

namespace PsiFinite

theorem powsUpK_zero (d q j top : ℕ) (E : List (ℕ × ℕ)) : powsUpK 0 d q j top E = E := rfl

theorem powsUpK_succ (f d q j top : ℕ) (E : List (ℕ × ℕ)) :
    powsUpK (f + 1) d q j top E =
      if q ≤ top then (q, j) :: powsUpK f d (q * d) (j + 1) top E else E := by
  show Bool.rec (motive := fun _ => List (ℕ × ℕ)) _ _ (Nat.ble q top) = _
  by_cases h : q ≤ top
  · rw [if_pos h, show Nat.ble q top = true from Nat.ble_eq_true_of_le h]; rfl
  · rw [if_neg h, show Nat.ble q top = false from by
      rw [Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')]

theorem powsK_zero (d q j lo top : ℕ) (E : List (ℕ × ℕ)) : powsK 0 d q j lo top E = E := rfl

theorem powsK_succ (f d q j lo top : ℕ) (E : List (ℕ × ℕ)) :
    powsK (f + 1) d q j lo top E =
      if q < lo then powsK f d (q * d) (j + 1) lo top E else powsUpK 64 d q j top E := by
  show Bool.rec (motive := fun _ => List (ℕ × ℕ)) _ _ (Nat.blt q lo) = _
  by_cases h : q < lo
  · rw [if_pos h, show Nat.blt q lo = true from by simpa using h]; rfl
  · rw [if_neg h, show Nat.blt q lo = false from by
      rw [Bool.eq_false_iff]; intro h'
      exact h (Nat.le_of_ble_eq_true h' : q + 1 ≤ lo)]

/-- The entries a power walk puts in front of `E`. -/
def PowSpec (d j lo top : ℕ) (new : List (ℕ × ℕ)) : Prop :=
  (∀ e, e ∈ new ↔ ∃ i, j ≤ i ∧ lo ≤ d ^ i ∧ d ^ i ≤ top ∧ e = (d ^ i, i)) ∧
    new.Pairwise (fun a b => a.1 < b.1)

theorem powsUpK_spec {d top : ℕ} (hd : 2 ≤ d) : ∀ (f j : ℕ) (E : List (ℕ × ℕ)),
    top < d ^ (j + f) → ∃ new, powsUpK f d (d ^ j) j top E = new ++ E ∧ PowSpec d j 0 top new := by
  have hmono : ∀ a b, a ≤ b → d ^ a ≤ d ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have hsmono : ∀ a b, a < b → d ^ a < d ^ b := fun a b h => Nat.pow_lt_pow_right hd h
  intro f
  induction f with
  | zero =>
    intro j E htop
    refine ⟨[], by simp [powsUpK_zero], ?_, List.Pairwise.nil⟩
    intro e; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i hi _ hle; have := hmono j i hi; simp at htop; omega
  | succ f ih =>
    intro j E htop
    rw [powsUpK_succ]
    by_cases hq : d ^ j ≤ top
    · rw [if_pos hq, ← pow_succ]
      obtain ⟨new, hnew, hspec, hpw⟩ := ih (j + 1) E (by rwa [show j + 1 + f = j + (f + 1) by ring])
      refine ⟨(d ^ j, j) :: new, by rw [hnew]; rfl, ?_, ?_⟩
      · intro e
        rw [List.mem_cons, hspec]
        constructor
        · rintro (rfl | ⟨i, hi, h0, h1, rfl⟩)
          · exact ⟨j, le_rfl, Nat.zero_le _, hq, rfl⟩
          · exact ⟨i, by omega, h0, h1, rfl⟩
        · rintro ⟨i, hi, h0, h1, rfl⟩
          rcases eq_or_lt_of_le hi with rfl | hi'
          · exact Or.inl rfl
          · exact Or.inr ⟨i, hi', h0, h1, rfl⟩
      · refine List.Pairwise.cons ?_ hpw
        intro b hb
        obtain ⟨i, hi, -, -, rfl⟩ := (hspec b).mp hb
        exact hsmono j i (by omega)
    · rw [if_neg hq]
      refine ⟨[], rfl, ?_, List.Pairwise.nil⟩
      intro e; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
      intro i hi _ hle; have := hmono j i hi; omega

theorem powsK_spec {d lo top : ℕ} (hd : 2 ≤ d) : ∀ (f j : ℕ) (E : List (ℕ × ℕ)),
    f ≤ 64 → top < d ^ (j + f) →
      ∃ new, powsK f d (d ^ j) j lo top E = new ++ E ∧ PowSpec d j lo top new := by
  have hmono : ∀ a b, a ≤ b → d ^ a ≤ d ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  intro f
  induction f with
  | zero =>
    intro j E _ htop
    refine ⟨[], by simp [powsK_zero], ?_, List.Pairwise.nil⟩
    intro e; simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i hi _ hle; have := hmono j i hi; simp at htop; omega
  | succ f ih =>
    intro j E hf htop
    rw [powsK_succ]
    by_cases hq : d ^ j < lo
    · rw [if_pos hq, ← pow_succ]
      obtain ⟨new, hnew, hspec, hpw⟩ :=
        ih (j + 1) E (by omega) (by rwa [show j + 1 + f = j + (f + 1) by ring])
      refine ⟨new, hnew, ?_, hpw⟩
      intro e; rw [hspec]
      constructor
      · rintro ⟨i, hi, h0, h1, rfl⟩; exact ⟨i, by omega, h0, h1, rfl⟩
      · rintro ⟨i, hi, h0, h1, rfl⟩
        rcases eq_or_lt_of_le hi with rfl | hi'
        · omega
        · exact ⟨i, hi', h0, h1, rfl⟩
    · rw [if_neg hq]
      obtain ⟨new, hnew, hspec, hpw⟩ := powsUpK_spec hd 64 j E
        (lt_of_lt_of_le htop (hmono _ _ (by omega)))
      refine ⟨new, hnew, ?_, hpw⟩
      intro e; rw [hspec]
      constructor
      · rintro ⟨i, hi, -, h1, rfl⟩; exact ⟨i, hi, le_trans (by omega) (hmono j i hi), h1, rfl⟩
      · rintro ⟨i, hi, -, h1, rfl⟩; exact ⟨i, hi, Nat.zero_le _, h1, rfl⟩

/-- `E`'s entries are powers of primes outside `l`. -/
def PowsOutside (l : List ℕ) (E : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∃ p, p.Prime ∧ p ∉ l ∧ ∃ i, 1 ≤ i ∧ e.1 = p ^ i

theorem prime_pow_ne {p q i k : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hi : 1 ≤ i) :
    p ^ i ≠ q ^ k := by
  intro h
  have : p ∣ q ^ k := h ▸ dvd_pow_self p (by omega)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow this))

/-- The prime powers collected by `sieveK`. -/
theorem sieveK_snd_spec {lo L hi top : ℕ} (htop : top < 2 ^ 66) : ∀ (l : List ℕ),
    l.Pairwise (· < ·) → (∀ d ∈ l, d.Prime) →
    ∀ (acc : ℕ) (E : List (ℕ × ℕ)), PowsOutside l E → E.Pairwise (fun a b => a.1 ≠ b.1) →
    let E' := (sieveK lo L hi top l acc E).2
    (∀ e, e ∈ E' ↔ e ∈ E ∨ ∃ d ∈ l, d * d ≤ hi ∧
        ∃ i, 2 ≤ i ∧ lo ≤ d ^ i ∧ d ^ i ≤ top ∧ e = (d ^ i, i)) ∧
      E'.Pairwise (fun a b => a.1 ≠ b.1) ∧ PowsOutside [] E' := by
  intro l
  induction l with
  | nil =>
    intro _ _ acc E hout hpw
    simp only [sieveK_nil, List.not_mem_nil, false_and, exists_false, or_false, implies_true,
      true_and]
    exact ⟨hpw, fun e he => by
      obtain ⟨p, hp, -, i, hi, he⟩ := hout e he; exact ⟨p, hp, by simp, i, hi, he⟩⟩
  | cons d ds ih =>
    intro hl hpr acc E hout hpw
    rw [List.pairwise_cons] at hl
    have hdp := hpr d List.mem_cons_self
    have hd2 := hdp.two_le
    by_cases h : d * d ≤ hi
    · rw [sieveK_cons_go h]
      obtain ⟨new, hnew, hspec, hnpw⟩ := powsK_spec (lo := lo) (top := top) hd2 64 2 E le_rfl
        (lt_of_lt_of_le htop (Nat.pow_le_pow_left hd2 _))
      have hdd : d * d = d ^ 2 := by ring
      rw [hdd, hnew]
      have hout' : PowsOutside ds (new ++ E) := by
        intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨i, hi, -, -, rfl⟩ := (hspec e).mp he
          exact ⟨d, hdp, fun hm => lt_irrefl d (hl.1 d hm), i, by omega, rfl⟩
        · obtain ⟨p, hp, hpl, i, hi, he⟩ := hout e he
          exact ⟨p, hp, fun hm => hpl (List.mem_cons_of_mem _ hm), i, hi, he⟩
      have hpw' : (new ++ E).Pairwise (fun a b => a.1 ≠ b.1) := by
        rw [List.pairwise_append]
        refine ⟨hnpw.imp (fun h => h.ne), hpw, ?_⟩
        intro a ha b hb
        obtain ⟨i, hi, -, -, rfl⟩ := (hspec a).mp ha
        obtain ⟨p, hp, hpl, k, -, hb⟩ := hout b hb
        rw [hb]
        exact prime_pow_ne hdp hp (fun e => hpl (e ▸ List.mem_cons_self)) (by omega)
      obtain ⟨hm, hpw'', hout''⟩ := ih hl.2 (fun e he => hpr e (List.mem_cons_of_mem _ he))
        (acc ||| combK lo L d) (new ++ E) hout' hpw'
      refine ⟨?_, hpw'', hout''⟩
      intro e
      rw [hm, List.mem_append, hspec]
      constructor
      · rintro ((⟨i, hi, h0, h1, rfl⟩ | he) | ⟨e', he', h2, rest⟩)
        · exact Or.inr ⟨d, List.mem_cons_self, h, i, hi, h0, h1, rfl⟩
        · exact Or.inl he
        · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h2, rest⟩
      · rintro (he | ⟨e', he', h2, rest⟩)
        · exact Or.inl (Or.inr he)
        · rcases List.mem_cons.mp he' with rfl | he'
          · obtain ⟨i, hi, h0, h1, rfl⟩ := rest; exact Or.inl (Or.inl ⟨i, hi, h0, h1, rfl⟩)
          · exact Or.inr ⟨e', he', h2, rest⟩
    · rw [sieveK_cons_stop (by omega)]
      refine ⟨?_, hpw, fun e he => by
        obtain ⟨p, hp, -, i, hi, he⟩ := hout e he; exact ⟨p, hp, by simp, i, hi, he⟩⟩
      intro e
      constructor
      · intro he; exact Or.inl he
      · rintro (he | ⟨e', he', h2, -⟩)
        · exact he
        · exfalso
          rcases List.mem_cons.mp he' with rfl | he'
          · exact h h2
          · have := hl.1 e' he'
            exact h (le_trans (Nat.mul_le_mul this.le this.le) h2)

end PsiFinite


/- === RSBounds.PsiFinite.Swar === -/

/-!
# SWAR counting

`fld t x k` is the `k`-th field of width `t` of `x`, and `cnt x a n` the number
of set bits of `x` in `[a, a+n)`. `swarK_fld` shows that after `w` rounds of
`swarK`, field `k` of width `2^w` holds `cnt X (2^w k) (2^w)`, for every field
inside the first `L` bits.
-/

namespace PsiFinite

/-- The `k`-th field of width `t`. -/
def fld (t x k : ℕ) : ℕ := (x >>> (t * k)) % 2 ^ t

/-- The number of set bits of `x` in `[a, a+n)`. -/
def cnt (x a n : ℕ) : ℕ := ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat

theorem cnt_add (x a n m : ℕ) : cnt x a (n + m) = cnt x a n + cnt x (a + n) m := by
  unfold cnt; rw [Finset.sum_range_add]; congr 1
  refine Finset.sum_congr rfl fun j _ => ?_; rw [Nat.add_assoc]

theorem cnt_le (x a n : ℕ) : cnt x a n ≤ n := by
  unfold cnt
  calc ∑ j ∈ Finset.range n, (x.testBit (a + j)).toNat ≤ ∑ _j ∈ Finset.range n, 1 :=
        Finset.sum_le_sum fun j _ => Bool.toNat_le _
    _ = n := by simp

theorem fld_one (x k : ℕ) : fld 1 x k = cnt x k 1 := by
  unfold fld cnt
  rw [Finset.sum_range_one, add_zero, one_mul, Nat.testBit, pow_one]
  rcases Nat.mod_two_eq_zero_or_one (x >>> k) with h | h <;> simp [h, Nat.one_and_eq_mod_two]

theorem fld_shiftRight (t x k : ℕ) : fld t (x >>> t) k = fld t x (k + 1) := by
  unfold fld; rw [← Nat.shiftRight_add]; congr 2; ring

theorem testBit_fld (t x k j : ℕ) :
    (fld t x k).testBit j = (decide (j < t) && x.testBit (t * k + j)) := by
  unfold fld; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- Fieldwise addition without carries. -/
theorem fld_add (t : ℕ) : ∀ k a b : ℕ, (∀ j ≤ k, fld t a j + fld t b j < 2 ^ t) →
    fld t (a + b) k = fld t a k + fld t b k := by
  intro k
  induction k with
  | zero =>
    intro a b h
    have h0 := h 0 le_rfl
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0 ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ k ih =>
    intro a b h
    have h0 := h 0 (Nat.zero_le _)
    simp only [fld, mul_zero, Nat.shiftRight_zero] at h0
    have hsplit : (a + b) >>> t = (a >>> t) + (b >>> t) := by
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.add_div (by positivity), if_neg (show ¬ 2 ^ t ≤ a % 2 ^ t + b % 2 ^ t by omega), add_zero]
    rw [← fld_shiftRight, hsplit, ih, fld_shiftRight, fld_shiftRight]
    intro j hj
    rw [fld_shiftRight, fld_shiftRight]
    exact h (j + 1) (by omega)

/-- A mask that selects the low half of each field of width `2s`, below `C`. -/
def HalfMask (s C M : ℕ) : Prop := ∀ i < C, M.testBit i = decide (i % (2 * s) < s)

theorem fld_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) (x &&& M) k = fld s x (2 * k) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_and]
  by_cases hj : j < s
  · have h2 : j < 2 * s := by omega
    rw [hM _ (by nlinarith)]
    have : (2 * s * k + j) % (2 * s) = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    simp [h2, hj, this, show s * (2 * k) = 2 * s * k by ring]
  · by_cases h2 : j < 2 * s
    · rw [hM _ (by nlinarith)]
      have : (2 * s * k + j) % (2 * s) = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
      simp [hj, this]
    · simp [h2, hj]

theorem fld_shift_land_mask {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C) :
    fld (2 * s) ((x >>> s) &&& M) k = fld s x (2 * k + 1) := by
  rw [fld_land_mask hM hk]
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_fld, testBit_fld, Nat.testBit_shiftRight]
  congr 2; ring

theorem fld_lt (t x k : ℕ) : fld t x k < 2 ^ t := Nat.mod_lt _ (by positivity)

/-- One SWAR round doubles the field width and adds neighbouring fields. -/
theorem fld_swar_round {s C M x k : ℕ} (hM : HalfMask s C M) (hk : 2 * s * (k + 1) ≤ C)
    (hsmall : ∀ j ≤ k, fld s x (2 * j) + fld s x (2 * j + 1) < 2 ^ (2 * s)) :
    fld (2 * s) ((x &&& M) + ((x >>> s) &&& M)) k = fld s x (2 * k) + fld s x (2 * k + 1) := by
  rw [fld_add, fld_land_mask hM hk, fld_shift_land_mask hM hk]
  intro j hj
  have hj' : 2 * s * (j + 1) ≤ C := le_trans (Nat.mul_le_mul_left _ (by omega)) hk
  rw [fld_land_mask hM hj', fld_shift_land_mask hM hj']
  exact hsmall j hj

/-- The SWAR masks built by `repK`. -/
theorem halfMask_repK (K s : ℕ) (hs : 0 < s) :
    HalfMask s (2 * s * 2 ^ K) (repK K (2 ^ s - 1) (s + s)) := by
  intro i hi
  have h2s : 0 < 2 * s := by omega
  rw [Bool.eq_iff_iff, testBit_repK, decide_eq_true_iff]
  constructor
  · rintro ⟨t, ht, hle, hb⟩
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff] at hb
    have e : i = 2 * s * t + (i - (s + s) * t) := by
      rw [show (s + s) * t = 2 * s * t by ring] at hle ⊢; omega
    rw [e, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; exact hb
  · intro hmod
    refine ⟨i / (2 * s), ?_, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul h2s).mpr (by rw [mul_comm]; exact hi)
    · rw [show s + s = 2 * s by ring]; exact Nat.mul_div_le i (2 * s)
    · rw [Nat.testBit_two_pow_sub_one, decide_eq_true_iff, show s + s = 2 * s by ring,
        ← Nat.mod_eq_sub_mul_div]; exact hmod

theorem swarK_zero (L x r : ℕ) : swarK L 0 x r = x := rfl

/-- One SWAR round, verbatim as in `swarK`. -/
noncomputable def swarRound (L r x : ℕ) : ℕ :=
  let s := Nat.shiftLeft 1 r
  let M := repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ r))))
    (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)
  Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)

theorem swarRound_eq (L r x : ℕ) : swarRound L r x =
    (x &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) +
      ((x >>> 2 ^ r) &&& repK (Nat.log2 (L >>> (r + 1)) + 1) (2 ^ (2 ^ r) - 1) (2 ^ r + 2 ^ r)) := by
  have h1 : Nat.shiftLeft 1 r = 2 ^ r := Nat.one_shiftLeft r
  have h2 : Nat.shiftLeft 1 (2 ^ r) = 2 ^ (2 ^ r) := Nat.one_shiftLeft _
  unfold swarRound; dsimp only; rw [h1, h2]; rfl

theorem swarK_succ (L w x r : ℕ) : swarK L (w + 1) x r = swarK L w (swarRound L r x) (r + 1) := by
  show Bool.rec (motive := fun _ => ℕ) (brk (swarK L w (swarRound L r x) (r + 1)))
    (brk (swarK L w 0 (r + 1))) (Nat.beq (swarRound L r x) 0) = _
  cases hb : Nat.beq (swarRound L r x) 0
  · rfl
  · show brk (swarK L w 0 (r + 1)) = _
    rw [brk_eq, Nat.eq_of_beq_eq_true hb]

theorem swar_cover (L r : ℕ) :
    L < 2 * 2 ^ r * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := by
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := @Nat.lt_log2_self (L / 2 ^ (r + 1))
  have h2 : 0 < 2 ^ (r + 1) := by positivity
  have h3 := Nat.lt_mul_div_succ L h2
  calc L < 2 ^ (r + 1) * (L / 2 ^ (r + 1) + 1) := h3
    _ ≤ 2 ^ (r + 1) * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 * 2 ^ r * 2 ^ (Nat.log2 (L / 2 ^ (r + 1)) + 1) := by ring

/-- After `w` rounds every field of width `2^(r+w)` inside the first `L` bits
holds the bit count of `X` in it. -/
theorem swarK_fld (L X : ℕ) : ∀ w r x : ℕ,
    (∀ k, 2 ^ r * (k + 1) ≤ L → fld (2 ^ r) x k = cnt X (2 ^ r * k) (2 ^ r)) →
    ∀ k, 2 ^ (r + w) * (k + 1) ≤ L →
      fld (2 ^ (r + w)) (swarK L w x r) k = cnt X (2 ^ (r + w) * k) (2 ^ (r + w)) := by
  intro w
  induction w with
  | zero => intro r x h k hk; simpa [swarK_zero] using h k hk
  | succ w ih =>
    intro r x h k hk
    rw [swarK_succ, show r + (w + 1) = (r + 1) + w by ring]
    apply ih
    · intro k' hk'
      set s := 2 ^ r
      have hs : 0 < s := by positivity
      have hM := halfMask_repK (Nat.log2 (L >>> (r + 1)) + 1) s hs
      have hcov : L < 2 * s * 2 ^ (Nat.log2 (L >>> (r + 1)) + 1) := swar_cover L r
      have h2 : 2 ^ (r + 1) = 2 * s := by rw [pow_succ]; ring
      rw [h2] at hk' ⊢
      rw [swarRound_eq, fld_swar_round hM (by nlinarith)]
      · rw [h (2 * k') (by nlinarith), h (2 * k' + 1) (by nlinarith),
          show s * (2 * k' + 1) = 2 * s * k' + s by ring, show s * (2 * k') = 2 * s * k' by ring,
          show 2 * s = s + s by ring, cnt_add]
      · intro j hj
        rw [h (2 * j) (by nlinarith), h (2 * j + 1) (by nlinarith)]
        have := cnt_le X (s * (2 * j)) s
        have := cnt_le X (s * (2 * j + 1)) s
        have : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
        omega
    · rwa [show r + (w + 1) = r + 1 + w by ring] at hk

/-- The block counts produced by `swarK`, read off by shifting and masking. -/
theorem swarK_block (L X w k : ℕ) (hk : 2 ^ w * (k + 1) ≤ L) :
    ((swarK L w X 0 >>> (2 ^ w * k)) &&& (2 ^ (2 ^ w) - 1)) = cnt X (2 ^ w * k) (2 ^ w) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  have := swarK_fld L X w 0 X (fun k _ => by simpa using fld_one X k) k (by simpa using hk)
  simpa [fld] using this

end PsiFinite


