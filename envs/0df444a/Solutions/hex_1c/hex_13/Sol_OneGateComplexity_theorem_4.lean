-- Prove2me | solution 1 for OneGateComplexity.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:09:21.131255+00:00
-- url     : https://prove2.me/submissions/c01bb0f2-80a5-4b61-8c2c-ce9274421996

import Mathlib
import Definitions.hex_3e.hex_6a.Def_OneGateComplexity_Kac

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity
namespace K4

/-- The two coordinates of an ordered pair. -/
def suppK {n : ℕ} (p : CoordPair n) : Finset (Idx n) := {p.1.1, p.1.2}

lemma card_suppK {n : ℕ} (p : CoordPair n) : (suppK p).card = 2 := Finset.card_pair p.2

/-- A real matrix fixes the basis vector `a` (row `a` and column `a` are those of the identity). -/
def Fixes {n : ℕ} (a : Idx n) (M : Matrix (Idx n) (Idx n) ℝ) : Prop :=
  (∀ y, M a y = if a = y then 1 else 0) ∧ (∀ x, M x a = if x = a then 1 else 0)

lemma fixes_one {n : ℕ} (a : Idx n) : Fixes a 1 := by
  constructor
  · intro y; simp [Matrix.one_apply]
  · intro x; simp [Matrix.one_apply]

lemma fixes_left_apply {n : ℕ} {a : Idx n} {M : Matrix (Idx n) (Idx n) ℝ} (hM : Fixes a M)
    (N : Matrix (Idx n) (Idx n) ℝ) (y : Idx n) : (M * N) a y = N a y := by
  rw [Matrix.mul_apply]
  simp_rw [hM.1]
  simp

lemma fixes_right_apply {n : ℕ} {a : Idx n} {M : Matrix (Idx n) (Idx n) ℝ} (hM : Fixes a M)
    (N : Matrix (Idx n) (Idx n) ℝ) (x : Idx n) : (N * M) x a = N x a := by
  rw [Matrix.mul_apply]
  simp_rw [hM.2]
  simp

lemma fixes_mul {n : ℕ} {a : Idx n} {M N : Matrix (Idx n) (Idx n) ℝ} (hM : Fixes a M)
    (hN : Fixes a N) : Fixes a (M * N) := by
  constructor
  · intro y; rw [fixes_left_apply hM]; exact hN.1 y
  · intro x; rw [fixes_right_apply hN]; exact hM.2 x

lemma givens_fixes {n : ℕ} (p : CoordPair n) (θ : Angle) (a : Idx n) (h : a ∉ suppK p) :
    Fixes a (givens p θ) := by
  have h1 : a ≠ p.1.1 := fun e => h (by simp [suppK, e])
  have h2 : a ≠ p.1.2 := fun e => h (by simp [suppK, e])
  constructor
  · intro y
    unfold givens
    simp [h1, h2]
  · intro x
    unfold givens
    simp [h1, h2]

lemma givens_diag {n : ℕ} (p : CoordPair n) (θ : Angle) :
    givens p θ p.1.1 p.1.1 = Real.Angle.cos θ := by
  unfold givens; simp

lemma step_fixes {n T : ℕ} (ω : Fin T → CoordPair n × Angle) (a : Idx n) (m : ℕ)
    (h : ∀ hm : m < T, a ∉ suppK (ω ⟨m, hm⟩).1) :
    Fixes a (if hm : m < T then kacStep (ω ⟨m, hm⟩) else 1) := by
  split_ifs with hm
  · exact givens_fixes _ _ a (h hm)
  · exact fixes_one a

lemma prefixProd_fixes {n T : ℕ} (ω : Fin T → CoordPair n × Angle) (a : Idx n) :
    ∀ m : ℕ, (∀ i : Fin T, i.val < m → a ∉ suppK (ω i).1) →
      Fixes a (prefixProd kacStep ω m)
  | 0, _ => by simp only [prefixProd]; exact fixes_one a
  | m + 1, h => by
    simp only [prefixProd]
    exact fixes_mul (step_fixes ω a m (fun hm => h ⟨m, hm⟩ (by simp)))
      (prefixProd_fixes ω a m (fun i hi => h i (by omega)))

lemma prefixProd_decompK {n T : ℕ} (ω : Fin T → CoordPair n × Angle) (a : Idx n) (j : Fin T)
    (hiso : ∀ i : Fin T, i ≠ j → a ∉ suppK (ω i).1) :
    ∀ m : ℕ, j.val < m → ∃ A : Matrix (Idx n) (Idx n) ℝ, Fixes a A ∧
      prefixProd kacStep ω m = A * kacStep (ω j) * prefixProd kacStep ω j.val := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hjm : j.val = m
    · refine ⟨1, fixes_one a, ?_⟩
      simp only [prefixProd, Matrix.one_mul]
      have hmT : m < T := hjm ▸ j.2
      rw [dif_pos hmT]
      have : (⟨m, hmT⟩ : Fin T) = j := Fin.ext hjm.symm
      rw [this, hjm]
    · obtain ⟨A, hA, hAe⟩ := ih (by omega)
      refine ⟨(if hm : m < T then kacStep (ω ⟨m, hm⟩) else 1) * A, ?_, ?_⟩
      · exact fixes_mul (step_fixes ω a m (fun hm => hiso ⟨m, hm⟩
          (fun h => hjm (by rw [← h])))) hA
      · simp only [prefixProd]
        rw [hAe]
        simp only [Matrix.mul_assoc]

lemma kacU_diag {n T : ℕ} (ω : Fin T → CoordPair n × Angle) (j : Fin T)
    (hiso : ∀ i : Fin T, i ≠ j → (ω j).1.1.1 ∉ suppK (ω i).1) :
    kacU ω (ω j).1.1.1 (ω j).1.1.1 = Real.Angle.cos (ω j).2 := by
  obtain ⟨A, hA, hAe⟩ := prefixProd_decompK ω (ω j).1.1.1 j hiso T j.2
  have hB := prefixProd_fixes ω (ω j).1.1.1 j.val
    (fun i hi => hiso i (fun h => by rw [h] at hi; omega))
  unfold kacU
  rw [hAe, Matrix.mul_assoc, fixes_left_apply hA, fixes_right_apply hB]
  exact givens_diag _ _

lemma entry_le_opNorm {n : ℕ} (M : Matrix (Idx n) (Idx n) ℝ) (a : Idx n) :
    |M a a| ≤ opNorm M := by
  have hv : ‖(WithLp.toLp 2 (Pi.single a (1 : ℝ)) : EuclideanSpace ℝ (Idx n))‖ = 1 := by
    rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  have h1 := (Matrix.toEuclideanCLM (n := Idx n) (𝕜 := ℝ) M).le_opNorm
    (WithLp.toLp 2 (Pi.single a 1) : EuclideanSpace ℝ (Idx n))
  rw [hv, mul_one, Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single_one] at h1
  have h2 := PiLp.norm_apply_le (WithLp.toLp 2 (M.col a) : EuclideanSpace ℝ (Idx n)) a
  simp only [PiLp.toLp_apply, Matrix.col_apply, Real.norm_eq_abs] at h2
  unfold opNorm
  linarith

open Classical in
/-- Isolated steps: their coordinate pairs are disjoint from all other pairs. -/
noncomputable def isoK {n T : ℕ} (e : Fin T → CoordPair n) : Finset (Fin T) :=
  Finset.univ.filter (fun j => ∀ i, i ≠ j → Disjoint (suppK (e i)) (suppK (e j)))

lemma det_kac {n T : ℕ} (ω : Fin T → CoordPair n × Angle) (V : Matrix (Idx n) (Idx n) ℝ)
    (h : opNorm (kacU ω - V) ≤ 1 / 2) :
    ∀ j ∈ isoK (fun i => (ω i).1),
      |Real.Angle.cos (ω j).2 - V (ω j).1.1.1 (ω j).1.1.1| ≤ 1 / 2 := by
  intro j hj
  simp only [isoK, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hiso : ∀ i : Fin T, i ≠ j → (ω j).1.1.1 ∉ suppK (ω i).1 := by
    intro i hij hin
    exact Finset.disjoint_left.mp (hj i hij) hin (by simp [suppK])
  have := entry_le_opNorm (kacU ω - V) (ω j).1.1.1
  rw [Matrix.sub_apply, kacU_diag ω j hiso] at this
  linarith


/-- The set of qubits touched by a support sequence. -/
noncomputable def UsetK {n T : ℕ} (e : Fin T → CoordPair n) : Finset (Idx n) :=
  Finset.univ.biUnion (fun j => suppK (e j))


lemma double_count {n T : ℕ} (e : Fin T → CoordPair n) :
    2 * (UsetK e).card + (T - (isoK e).card) ≤ 4 * T := by
  classical
  set U := UsetK e with hU
  set m : Idx n → ℕ := fun q => (Finset.univ.filter (fun j => q ∈ suppK (e j))).card with hm
  have hsuppU : ∀ j, suppK (e j) ⊆ U := fun j =>
    Finset.subset_biUnion_of_mem (fun j => suppK (e j)) (Finset.mem_univ j)
  have hsum : ∑ q ∈ U, m q = 2 * T := by
    have : ∑ q ∈ U, m q = ∑ j, (suppK (e j)).card := by
      simp only [m, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hsuppU j)]
    rw [this]
    simp [card_suppK, mul_comm]
  have hm1 : ∀ q ∈ U, 1 ≤ m q := by
    intro q hq
    simp only [U, UsetK, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    obtain ⟨j, hj⟩ := hq
    exact Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  set U1 := U.filter (fun q => m q = 1) with hU1
  have hA : 2 * U.card ≤ 2 * T + U1.card := by
    have h1 : ∑ q ∈ U, 2 ≤ ∑ q ∈ U, (m q + if m q = 1 then 1 else 0) :=
      Finset.sum_le_sum (fun q hq => by have := hm1 q hq; split_ifs <;> omega)
    rw [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const, smul_eq_mul, hsum] at h1
    rw [hU1]
    omega
  have hB : U1.card + (T - (isoK e).card) ≤ 2 * T := by
    have hsub : U1 ⊆ Finset.univ.biUnion (fun j => suppK (e j) ∩ U1) := by
      intro q hq
      have hqU : q ∈ U := Finset.mem_of_mem_filter q hq
      simp only [U, UsetK, Finset.mem_biUnion, Finset.mem_univ, true_and] at hqU
      obtain ⟨j, hj⟩ := hqU
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_inter.mpr ⟨hj, hq⟩⟩
    have h1 : U1.card ≤ ∑ j, (suppK (e j) ∩ U1).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∀ j, (suppK (e j) ∩ U1).card ≤ if j ∈ isoK e then 2 else 1 := by
      intro j
      split_ifs with hj
      · exact (Finset.card_le_card Finset.inter_subset_left).trans (card_suppK _).le
      · simp only [isoK, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hj
        obtain ⟨i, hij, hnd⟩ := hj
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨q, hqi, hqj⟩ := hnd
        have hq2 : 2 ≤ m q := by
          have : ({i, j} : Finset (Fin T)) ⊆ Finset.univ.filter (fun k => q ∈ suppK (e k)) := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [hqi, hqj]
          have := Finset.card_le_card this
          rw [Finset.card_pair hij] at this
          exact this
        have hqU1 : q ∉ U1 := by
          intro h
          have := (Finset.mem_filter.mp h).2
          omega
        have hsub2 : suppK (e j) ∩ U1 ⊆ (suppK (e j)).erase q := by
          intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.mem_erase.mpr ⟨fun h => hqU1 (h ▸ hx.2), hx.1⟩
        have := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem hqj, card_suppK] at this
        exact this
    have h3 : ∑ j, (if j ∈ isoK e then 2 else 1) = 2 * (isoK e).card + (T - (isoK e).card) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one]
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin T)))
        (fun j => j ∈ isoK e)
      rw [Finset.card_univ, Fintype.card_fin] at this
      have h4 : (Finset.univ.filter (fun j => j ∈ isoK e)).card = (isoK e).card := by
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h4] at this ⊢
      omega
    have hiso_le : (isoK e).card ≤ T := by
      have := Finset.card_le_univ (isoK e)
      simpa using this
    have := (h1.trans (Finset.sum_le_sum (fun j _ => h2 j)))
    rw [h3] at this
    omega
  omega



lemma real_bound (n s T : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hsn : s ≤ n) (hs2T : s ≤ 2 * T)
    (h4 : T ≤ 4 * (2 * T - s)) (hn : 0 < n)
    (hTn : (2 * T : ℝ) ≤ Real.exp (-(4 * (β + 2))) * n) :
    (n.choose s : ℝ) * (((s : ℝ) / n) ^ 2) ^ T ≤ Real.exp (-(β * T)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set ρ := Real.exp (-(4 * (β + 2))) with hρ
  have hρpos : 0 < ρ := Real.exp_pos _
  have hsn' : (s : ℝ) / n ≤ ρ := by
    rw [div_le_iff₀ hnR]
    have : (s : ℝ) ≤ 2 * T := by exact_mod_cast hs2T
    linarith
  have hs0 : (0 : ℝ) ≤ (s : ℝ) / n := by positivity
  -- choose bound
  have hch : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
  have hfac : (s : ℝ) ^ s / s.factorial ≤ Real.exp s := Real.pow_div_factorial_le_exp (s : ℝ) (by positivity) s
  have hm : 2 * T = s + (2 * T - s) := by omega
  have hpow : (((s : ℝ) / n) ^ 2) ^ T = ((s : ℝ) / n) ^ s * ((s : ℝ) / n) ^ (2 * T - s) := by
    rw [← pow_mul, ← pow_add]; congr 1
  have key1 : (n : ℝ) ^ s / s.factorial * ((s : ℝ) / n) ^ s = (s : ℝ) ^ s / s.factorial := by
    rw [div_pow]
    field_simp
  have hrest : ((s : ℝ) / n) ^ (2 * T - s) ≤ ρ ^ (2 * T - s) :=
    pow_le_pow_left₀ hs0 hsn' _
  have hρpow : ρ ^ (2 * T - s) = Real.exp (-(4 * (β + 2)) * ((2 * T - s : ℕ) : ℝ)) := by
    rw [hρ, ← Real.exp_nat_mul]; ring_nf
  have h4R : (T : ℝ) ≤ 4 * ((2 * T - s : ℕ) : ℝ) := by exact_mod_cast h4
  have hsR : (s : ℝ) ≤ 2 * T := by exact_mod_cast hs2T
  calc (n.choose s : ℝ) * (((s : ℝ) / n) ^ 2) ^ T
      ≤ (n : ℝ) ^ s / s.factorial * (((s : ℝ) / n) ^ 2) ^ T := by
        apply mul_le_mul_of_nonneg_right hch; positivity
    _ = (s : ℝ) ^ s / s.factorial * ((s : ℝ) / n) ^ (2 * T - s) := by
        rw [hpow, ← mul_assoc, key1]
    _ ≤ Real.exp s * ρ ^ (2 * T - s) := by
        apply mul_le_mul hfac hrest (by positivity) (Real.exp_pos _).le
    _ = Real.exp (s + -(4 * (β + 2)) * ((2 * T - s : ℕ) : ℝ)) := by
        rw [hρpow, ← Real.exp_add]
    _ ≤ Real.exp (-(β * T)) := by
        apply Real.exp_le_exp.mpr
        have hβ' : -(4 * (β + 2)) * ((2 * T - s : ℕ) : ℝ) ≤ -((β + 2) * T) := by
          have hm0 : (0 : ℝ) ≤ ((2 * T - s : ℕ) : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith



open Classical in
/-- Ordered pairs inside a set of coordinates. -/
noncomputable def pairsInK {n : ℕ} (Q : Finset (Idx n)) : Finset (CoordPair n) :=
  Finset.univ.filter (fun p => p.1.1 ∈ Q ∧ p.1.2 ∈ Q)

lemma card_pairsInK {n : ℕ} (Q : Finset (Idx n)) :
    (pairsInK Q).card = Q.card * Q.card - Q.card := by
  classical
  rw [← Finset.offDiag_card Q]
  apply Finset.card_bij (fun p _ => p.1)
  · intro p hp
    simp only [pairsInK, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [Finset.mem_offDiag, hp.1, hp.2, p.2]
  · intro p1 _ p2 _ h; exact Subtype.ext h
  · intro b hb
    simp only [Finset.mem_offDiag] at hb
    exact ⟨⟨b, hb.2.2⟩, by simp [pairsInK, hb.1, hb.2.1], rfl⟩

lemma card_coordPair (n : ℕ) :
    Fintype.card (CoordPair n) = Fintype.card (Idx n) * Fintype.card (Idx n) -
      Fintype.card (Idx n) := by
  classical
  have h := card_pairsInK (Finset.univ : Finset (Idx n))
  have h2 : pairsInK (Finset.univ : Finset (Idx n)) = Finset.univ := by
    ext p; simp [pairsInK]
  rw [h2, Finset.card_univ, Finset.card_univ] at h
  exact h

lemma ratio_leK {n : ℕ} (Q : Finset (Idx n)) (hQn : Q.card ≤ Fintype.card (Idx n))
    (hn : 2 ≤ Fintype.card (Idx n)) :
    ((pairsInK Q).card : ℝ≥0∞) / (Fintype.card (CoordPair n) : ℝ≥0∞) ≤
      ENNReal.ofReal (((Q.card : ℝ) / Fintype.card (Idx n)) ^ 2) := by
  set N := Fintype.card (Idx n) with hN
  set a := (pairsInK Q).card
  set b := Fintype.card (CoordPair n)
  set q := Q.card
  have ha : a = q * q - q := card_pairsInK Q
  have hb : b = N * N - N := card_coordPair n
  have hq1 : q ≤ q * q := Nat.le_mul_self q
  have hn1 : N ≤ N * N := Nat.le_mul_self N
  have haR : (a : ℝ) = (q : ℝ) * q - q := by
    rw [ha]; push_cast [Nat.cast_sub hq1]; ring
  have hbR : (b : ℝ) = (N : ℝ) * N - N := by
    rw [hb]; push_cast [Nat.cast_sub hn1]; ring
  have hnR : (2 : ℝ) ≤ N := by exact_mod_cast hn
  have hqn : (q : ℝ) ≤ N := by exact_mod_cast hQn
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hbpos : (0 : ℝ) < b := by rw [hbR]; nlinarith
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_div_of_pos hbpos]
  apply ENNReal.ofReal_le_ofReal
  rw [div_pow, div_le_div_iff₀ hbpos (by positivity), haR, hbR]
  nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hqn),
    mul_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hqn)) (by linarith : (0:ℝ) ≤ N)]

lemma partAK (n T : ℕ) (β : ℝ) (hβ : 0 ≤ β) (hT : 1 ≤ T)
    (hTn : (T : ℝ) ≤ Real.exp (-(4 * (β + 2))) / 2 * Fintype.card (Idx n)) :
    (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))))
      {e | 2 * (isoK e).card < T} ≤ ENNReal.ofReal (Real.exp (-(β * T))) := by
  classical
  set N := Fintype.card (Idx n) with hN
  set s := 7 * T / 4 with hs
  have hρle : Real.exp (-(4 * (β + 2))) ≤ 1 := by
    rw [Real.exp_le_one_iff]; linarith
  have hρpos : 0 < Real.exp (-(4 * (β + 2))) := Real.exp_pos _
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h2Tn : (2 * T : ℝ) ≤ N := by nlinarith
  have h2T : 2 * T ≤ N := by exact_mod_cast h2Tn
  have hn2 : 2 ≤ N := by omega
  have hsn : s ≤ N := by omega
  have hsub : {e : Fin T → CoordPair n | 2 * (isoK e).card < T} ⊆
      ⋃ Q ∈ (Finset.univ : Finset (Idx n)).powersetCard s,
        Set.univ.pi (fun _ : Fin T => (↑(pairsInK Q) : Set (CoordPair n))) := by
    intro e he
    simp only [Set.mem_setOf_eq] at he
    have hdc := double_count e
    have hiso_le : (isoK e).card ≤ T := by
      have := Finset.card_le_univ (isoK e)
      simpa using this
    have hU : (UsetK e).card ≤ s := by omega
    obtain ⟨Q, hUQ, _, hQ⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ (UsetK e)) hU
      (by rw [Finset.card_univ]; exact hsn)
    simp only [Set.mem_iUnion]
    refine ⟨Q, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hQ⟩, ?_⟩
    intro j _
    have h1 : (e j).1.1 ∈ UsetK e := by
      simp only [UsetK, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp [suppK]⟩
    have h2 : (e j).1.2 ∈ UsetK e := by
      simp only [UsetK, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨j, by simp [suppK]⟩
    simp only [pairsInK, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨hUQ h1, hUQ h2⟩
  have hterm : ∀ Q ∈ (Finset.univ : Finset (Idx n)).powersetCard s,
      (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))))
        (Set.univ.pi (fun _ : Fin T => (↑(pairsInK Q) : Set (CoordPair n)))) ≤
        ENNReal.ofReal ((((s : ℝ) / N) ^ 2) ^ T) := by
    intro Q hQ
    rw [Finset.mem_powersetCard] at hQ
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow (by positivity)]
    apply pow_le_pow_left₀ (zero_le)
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset]
    have := ratio_leK Q (hQ.2 ▸ hsn) hn2
    rw [hQ.2] at this
    exact this
  calc (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))))
        {e | 2 * (isoK e).card < T}
      ≤ (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))))
        (⋃ Q ∈ (Finset.univ : Finset (Idx n)).powersetCard s,
          Set.univ.pi (fun _ : Fin T => (↑(pairsInK Q) : Set (CoordPair n)))) := measure_mono hsub
    _ ≤ ∑ Q ∈ (Finset.univ : Finset (Idx n)).powersetCard s,
          (Measure.pi (fun _ : Fin T => ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))))
            (Set.univ.pi (fun _ : Fin T => (↑(pairsInK Q) : Set (CoordPair n)))) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _Q ∈ (Finset.univ : Finset (Idx n)).powersetCard s,
          ENNReal.ofReal ((((s : ℝ) / N) ^ 2) ^ T) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((N.choose s : ℝ) * (((s : ℝ) / N) ^ 2) ^ T) := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (-(β * T))) := by
        apply ENNReal.ofReal_le_ofReal
        apply real_bound N s T β hβ hsn (by omega) (by omega) (by omega)
        linarith


lemma cos_bound (x : ℝ) :
    angleUnif {θ : Angle | |Real.Angle.cos θ - x| ≤ 1 / 2} ≤ ENNReal.ofReal (3 / 4) := by
  rw [show angleUnif = (AddCircle.haarAddCircle : Measure Angle) from rfl]
  set A : Set Angle := {θ : Angle | |Real.Angle.cos θ - x| ≤ 1 / 2} with hA
  have hcont : Continuous (fun θ : Angle => Real.Angle.cos θ) := Real.Angle.continuous_cos
  have hAc : IsClosed A := isClosed_le ((hcont.sub continuous_const).abs) continuous_const
  have hAm : MeasurableSet A := IsClosed.measurableSet (α := Angle) hAc
  set s₁ : Angle := ((Real.pi / 2 : ℝ) : Angle) with hs₁
  set s₂ : Angle := ((Real.pi : ℝ) : Angle) with hs₂
  set s₃ : Angle := ((Real.pi : ℝ) : Angle) + ((Real.pi / 2 : ℝ) : Angle) with hs₃
  have c1 : ∀ θ : Angle, Real.Angle.cos (s₁ + θ) = -Real.Angle.sin θ := by
    intro θ; rw [add_comm]; exact Real.Angle.cos_add_pi_div_two θ
  have c2 : ∀ θ : Angle, Real.Angle.cos (s₂ + θ) = -Real.Angle.cos θ := by
    intro θ; rw [add_comm]; exact Real.Angle.cos_add_pi θ
  have c3 : ∀ θ : Angle, Real.Angle.cos (s₃ + θ) = Real.Angle.sin θ := by
    intro θ
    have e : s₃ + θ = (θ + ((Real.pi : ℝ) : Angle)) + ((Real.pi / 2 : ℝ) : Angle) := by
      rw [hs₃]; abel
    rw [e]
    have h1 : Real.Angle.cos ((θ + ((Real.pi : ℝ) : Angle)) + ((Real.pi / 2 : ℝ) : Angle)) =
        -Real.Angle.sin (θ + ((Real.pi : ℝ) : Angle)) := Real.Angle.cos_add_pi_div_two _
    have h2 : Real.Angle.sin (θ + ((Real.pi : ℝ) : Angle)) = -Real.Angle.sin θ :=
      Real.Angle.sin_add_pi _
    rw [h1, h2, neg_neg]
  have hnot : ∀ θ : Angle, ¬ (θ ∈ A ∧ s₁ + θ ∈ A ∧ s₂ + θ ∈ A ∧ s₃ + θ ∈ A) := by
    rintro θ ⟨h0, h1, h2, h3⟩
    simp only [hA, Set.mem_setOf_eq, c1, c2, c3] at h0 h1 h2 h3
    rw [abs_le] at h0 h1 h2 h3
    have hc := Real.Angle.cos_sq_add_sin_sq θ
    have hcos : |Real.Angle.cos θ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have hsin : |Real.Angle.sin θ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
    have e1 : Real.Angle.cos θ ^ 2 ≤ 1 / 4 := by
      have := sq_abs (Real.Angle.cos θ)
      nlinarith [abs_nonneg (Real.Angle.cos θ)]
    have e2 : Real.Angle.sin θ ^ 2 ≤ 1 / 4 := by
      have := sq_abs (Real.Angle.sin θ)
      nlinarith [abs_nonneg (Real.Angle.sin θ)]
    linarith
  set μ : Measure Angle := AddCircle.haarAddCircle with hμ
  have hinv : ∀ s : Angle, μ.real ((fun θ => s + θ) ⁻¹' A) = μ.real A := by
    intro s
    unfold Measure.real
    rw [measure_preimage_add]
  have hm : ∀ s : Angle, MeasurableSet ((fun θ => s + θ) ⁻¹' A) :=
    fun s => (measurable_const_add s) hAm
  set f : Angle → Angle → ℝ := fun s => ((fun θ => s + θ) ⁻¹' A).indicator (1 : Angle → ℝ)
    with hf
  have hi : ∀ s : Angle, ∫ θ, f s θ ∂μ = μ.real A := by
    intro s; rw [hf]; simp only; rw [integral_indicator_one (hm s), hinv]
  have hint : ∀ s : Angle, Integrable (f s) μ :=
    fun s => (integrable_const (1 : ℝ)).indicator (hm s)
  have hpt : ∀ θ : Angle, f 0 θ + f s₁ θ + f s₂ θ + f s₃ θ ≤ 3 := by
    intro θ
    have := hnot θ
    simp only [hf, Set.indicator, Set.mem_preimage, zero_add, Pi.one_apply]
    by_cases h0 : θ ∈ A <;> by_cases h1 : s₁ + θ ∈ A <;> by_cases h2 : s₂ + θ ∈ A <;>
      by_cases h3 : s₃ + θ ∈ A <;> simp only [h0, h1, h2, h3, if_true, if_false] <;> norm_num
    exact this ⟨h0, h1, h2, h3⟩
  have i2 : Integrable (fun θ => f 0 θ + f s₁ θ) μ := (hint 0).add (hint s₁)
  have i3 : Integrable (fun θ => f 0 θ + f s₁ θ + f s₂ θ) μ := i2.add (hint s₂)
  have i4 : Integrable (fun θ => f 0 θ + f s₁ θ + f s₂ θ + f s₃ θ) μ := i3.add (hint s₃)
  have hsum : ∫ θ, (f 0 θ + f s₁ θ + f s₂ θ + f s₃ θ) ∂μ = 4 * μ.real A := by
    rw [integral_add i3 (hint s₃), integral_add i2 (hint s₂), integral_add (hint 0) (hint s₁),
      hi, hi, hi, hi]
    ring
  have hle : ∫ θ, (f 0 θ + f s₁ θ + f s₂ θ + f s₃ θ) ∂μ ≤ ∫ _θ, (3 : ℝ) ∂μ :=
    integral_mono i4 (integrable_const _) hpt
  rw [hsum, integral_const, probReal_univ, one_smul] at hle
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  linarith

lemma pow_bound (T k : ℕ) (hk : T ≤ 2 * k) :
    ((3 : ℝ) / 4) ^ k ≤ Real.exp (-(Real.log (4 / 3) / 2 * T)) := by
  have hl : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have h34 : ((3 : ℝ) / 4) = Real.exp (-Real.log (4 / 3)) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [h34, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have : (T : ℝ) ≤ 2 * k := by exact_mod_cast hk
  nlinarith

instance angleUnif_prob : IsProbabilityMeasure angleUnif := by
  unfold angleUnif; infer_instance

end K4

open K4 in
theorem kac_main : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T →
    (T : ℝ) ≤ c₀ * 2 ^ n →
      ∀ V : SON n,
        (kacLaw n T).real {ω | opNorm (kacU ω - (V : Matrix (Idx n) (Idx n) ℝ)) ≤ 1 / 2} ≤
          Real.exp (-(a * T)) := by
  classical
  set κ := Real.log (4 / 3) / 2 with hκ
  have hκpos : 0 < κ := by
    have : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    positivity
  set a := κ / 2 with ha
  have hapos : 0 < a := by positivity
  set δ := 1 - Real.exp (-a) with hδ
  have hδpos : 0 < δ := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hδle : δ ≤ 1 := by have := Real.exp_pos (-a); linarith
  set L := -Real.log δ with hL
  have hL0 : 0 ≤ L := neg_nonneg.mpr (Real.log_nonpos hδpos.le hδle)
  have hexpL : Real.exp (-L) = δ := by rw [hL, neg_neg, Real.exp_log hδpos]
  set β := a + L with hβ
  have hβ0 : 0 ≤ β := by linarith
  set c₀ := Real.exp (-(4 * (β + 2))) / 2 with hc₀
  refine ⟨c₀, by positivity, a, hapos, ?_⟩
  intro n T hT hTn V
  have hT1 : 1 ≤ T := by omega
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hcardN : (Fintype.card (Idx n) : ℝ) = 2 ^ n := by simp
  have hc0le : c₀ ≤ 1 / 2 := by
    have : Real.exp (-(4 * (β + 2))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [hc₀]; linarith
  have hn4 : (4 : ℝ) ≤ 2 ^ n := by
    have hn0 : (0 : ℝ) ≤ 2 ^ n := by positivity
    nlinarith
  have hn1 : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    rw [this] at hn4; norm_num at hn4
  have : Nonempty (CoordPair n) := by
    refine ⟨⟨((fun _ => 0), (fun _ => 1)), ?_⟩⟩
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  set μe := Measure.pi (fun _ : Fin T =>
    ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))) with hμe
  set μg := Measure.pi (fun _ : Fin T => angleUnif) with hμg
  have hφ := measurePreserving_arrowProdEquivProdArrow (CoordPair n) Angle (Fin T)
    (fun _ => ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))) (fun _ => angleUnif)
  set φ := MeasurableEquiv.arrowProdEquivProdArrow (CoordPair n) Angle (Fin T) with hφdef
  have hkl : kacLaw n T = Measure.pi (fun _ : Fin T =>
      (ProbabilityTheory.uniformOn (Set.univ : Set (CoordPair n))).prod angleUnif) := rfl
  set Vm : Matrix (Idx n) (Idx n) ℝ := (V : Matrix (Idx n) (Idx n) ℝ) with hVm
  set B₁ : Set ((Fin T → CoordPair n) × (Fin T → Angle)) := {q | 2 * (isoK q.1).card < T}
    with hB₁
  set B₂ : Set ((Fin T → CoordPair n) × (Fin T → Angle)) :=
    {q | T ≤ 2 * (isoK q.1).card ∧ ∀ j ∈ isoK q.1,
      |Real.Angle.cos (q.2 j) - Vm (q.1 j).1.1 (q.1 j).1.1| ≤ 1 / 2} with hB₂
  have hsub : {ω : Fin T → CoordPair n × Angle | opNorm (kacU ω - Vm) ≤ 1 / 2} ⊆
      φ ⁻¹' (B₁ ∪ B₂) := by
    intro ω hω
    have hb := det_kac ω Vm hω
    have e1 : (φ ω).1 = fun i => (ω i).1 := rfl
    have e2 : (φ ω).2 = fun i => (ω i).2 := rfl
    show (φ ω) ∈ B₁ ∪ B₂
    simp only [hB₁, hB₂, Set.mem_union, Set.mem_setOf_eq, e1, e2]
    by_cases h : 2 * (isoK (fun i => (ω i).1)).card < T
    · exact Or.inl h
    · exact Or.inr ⟨by omega, hb⟩
  have hB1 : (μe.prod μg) B₁ ≤ ENNReal.ofReal (Real.exp (-(β * T))) := by
    have : B₁ = {e : Fin T → CoordPair n | 2 * (isoK e).card < T} ×ˢ Set.univ := by
      ext q; simp [hB₁]
    rw [this, Measure.prod_prod, measure_univ, mul_one]
    exact partAK n T β hβ0 hT1 (by rw [hcardN]; rw [hc₀] at hTn; exact hTn)
  have hB2 : (μe.prod μg) B₂ ≤ ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
    set F := (Finset.univ : Finset (Fin T → CoordPair n)).filter
      (fun e => T ≤ 2 * (isoK e).card) with hF
    set G : (Fin T → CoordPair n) → Set (Fin T → Angle) := fun e =>
      {θ | ∀ j ∈ isoK e, |Real.Angle.cos (θ j) - Vm (e j).1.1 (e j).1.1| ≤ 1 / 2} with hG
    have hsub2 : B₂ ⊆ ⋃ e ∈ F, ({e} : Set (Fin T → CoordPair n)) ×ˢ G e := by
      intro q hq
      simp only [Set.mem_iUnion]
      refine ⟨q.1, by simp [hF, hq.1], ?_⟩
      exact ⟨rfl, hq.2⟩
    have hGb : ∀ e ∈ F, μg (G e) ≤ ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
      intro e he
      have hS : T ≤ 2 * (isoK e).card := (Finset.mem_filter.mp he).2
      have hGsub : G e ⊆ Set.univ.pi (fun j => if j ∈ isoK e then
          {t : Angle | |Real.Angle.cos t - Vm (e j).1.1 (e j).1.1| ≤ 1 / 2} else Set.univ) := by
        intro θ hθ j _
        by_cases hj : j ∈ isoK e
        · simp only [hj, if_true, Set.mem_setOf_eq]; exact hθ j hj
        · simp only [hj, if_false, Set.mem_univ]
      refine (measure_mono hGsub).trans ?_
      rw [Measure.pi_pi]
      have hfac : ∀ j, angleUnif (if j ∈ isoK e then
          {t : Angle | |Real.Angle.cos t - Vm (e j).1.1 (e j).1.1| ≤ 1 / 2} else Set.univ) ≤
          if j ∈ isoK e then ENNReal.ofReal (3 / 4) else 1 := by
        intro j
        by_cases hj : j ∈ isoK e
        · simp only [hj, if_true]; exact cos_bound _
        · simp only [hj, if_false, measure_univ, le_refl]
      refine (Finset.prod_le_prod' (fun j _ => hfac j)).trans ?_
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
        ← ENNReal.ofReal_pow (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have := pow_bound T (isoK e).card hS
      have h2a : 2 * a = Real.log (4 / 3) / 2 := by rw [ha, hκ]; ring
      rw [h2a]; exact this
    calc (μe.prod μg) B₂
        ≤ (μe.prod μg) (⋃ e ∈ F, ({e} : Set (Fin T → CoordPair n)) ×ˢ G e) := measure_mono hsub2
      _ ≤ ∑ e ∈ F, (μe.prod μg) (({e} : Set (Fin T → CoordPair n)) ×ˢ G e) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ e ∈ F, μe ({e} : Set (Fin T → CoordPair n)) *
            ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
          apply Finset.sum_le_sum
          intro e he
          rw [Measure.prod_prod]
          gcongr
          exact hGb e he
      _ = μe (↑F) * ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
          rw [← Finset.sum_mul]
          congr 1
          have := sum_measure_preimage_singleton (μ := μe) F (f := id)
            (fun y _ => (Set.toFinite _).measurableSet)
          simpa using this
      _ ≤ 1 * ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
          gcongr; exact prob_le_one
      _ = ENNReal.ofReal (Real.exp (-(2 * a * T))) := one_mul _
  have hmeas : (kacLaw n T) {ω : Fin T → CoordPair n × Angle | opNorm (kacU ω - Vm) ≤ 1 / 2} ≤
      ENNReal.ofReal (Real.exp (-(β * T))) + ENNReal.ofReal (Real.exp (-(2 * a * T))) := by
    calc (kacLaw n T) {ω : Fin T → CoordPair n × Angle | opNorm (kacU ω - Vm) ≤ 1 / 2}
        ≤ (kacLaw n T) (φ ⁻¹' (B₁ ∪ B₂)) := measure_mono hsub
      _ ≤ (μe.prod μg) (B₁ ∪ B₂) := by rw [hkl]; exact hφ.measure_preimage_le _
      _ ≤ (μe.prod μg) B₁ + (μe.prod μg) B₂ := measure_union_le _ _
      _ ≤ _ := add_le_add hB1 hB2
  have hreal : (kacLaw n T).real {ω : Fin T → CoordPair n × Angle |
      opNorm (kacU ω - Vm) ≤ 1 / 2} ≤ Real.exp (-(β * T)) + Real.exp (-(2 * a * T)) := by
    have := ENNReal.toReal_mono (by finiteness) hmeas
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at this
    exact this
  refine hreal.trans ?_
  have e1 : Real.exp (-(β * T)) = Real.exp (-(a * T)) * Real.exp (-(L * T)) := by
    rw [← Real.exp_add, hβ]; ring_nf
  have e2 : Real.exp (-(L * T)) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by nlinarith)
  have e3 : Real.exp (-(2 * a * T)) = Real.exp (-(a * T)) * Real.exp (-(a * T)) := by
    rw [← Real.exp_add]; ring_nf
  have e4 : Real.exp (-(a * T)) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by nlinarith)
  have hpos : 0 < Real.exp (-(a * T)) := Real.exp_pos _
  rw [e1, e3]
  calc Real.exp (-(a * T)) * Real.exp (-(L * T)) + Real.exp (-(a * T)) * Real.exp (-(a * T))
      ≤ Real.exp (-(a * T)) * Real.exp (-L) + Real.exp (-(a * T)) * Real.exp (-a) := by
        gcongr
    _ = Real.exp (-(a * T)) := by rw [hexpL, hδ]; ring

end OneGateComplexity

open OneGateComplexity

/-- Theorem 4 (arXiv:2609.17457v1, p. 21): Kac's walk small-ball estimate. -/
theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T → (T : ℝ) ≤ c₀ * 2 ^ n →
      ∀ V : SON n,
        (kacLaw n T).real {ω | opNorm (kacU ω - (V : Matrix (Idx n) (Idx n) ℝ)) ≤ 1 / 2} ≤
          Real.exp (-(a * T)) := kac_main
