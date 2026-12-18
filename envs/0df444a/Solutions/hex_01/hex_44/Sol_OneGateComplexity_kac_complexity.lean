-- Prove2me | solution 1 for OneGateComplexity.kac_complexity
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:20:23.746824+00:00
-- url     : https://prove2.me/submissions/6f9139a2-b4b0-4309-8adb-99b10887ee7e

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
      ∀ V : Matrix (Idx n) (Idx n) ℝ,
        (kacLaw n T).real {ω | opNorm (kacU ω - V) ≤ 1 / 2} ≤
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
  set Vm : Matrix (Idx n) (Idx n) ℝ := V with hVm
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

namespace OneGateComplexity
namespace KC

def AgreeOff {n : ℕ} (e : Pair n) (x y : Idx n) : Prop :=
  ∀ k, k ≠ e.1.1 → k ≠ e.1.2 → x k = y k

lemma pair_ne {n : ℕ} (e : Pair n) : e.1.1 ≠ e.1.2 := ne_of_lt e.2

open Classical in
lemma embed2_apply {n : ℕ} (e : Pair n) (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (x y : Idx n) :
    embed2 e g x y = if AgreeOff e x y then g (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0 := by
  unfold embed2 AgreeOff
  split_ifs <;> rfl

def upd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : Idx n :=
  Function.update (Function.update x e.1.1 u.1) e.1.2 u.2

lemma upd_fst {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : upd e x u e.1.1 = u.1 := by
  unfold upd
  rw [Function.update_of_ne (pair_ne e), Function.update_self]

lemma upd_snd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : upd e x u e.1.2 = u.2 := by
  unfold upd
  rw [Function.update_self]

lemma upd_other {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) (k : Fin n)
    (h1 : k ≠ e.1.1) (h2 : k ≠ e.1.2) : upd e x u k = x k := by
  unfold upd
  rw [Function.update_of_ne h2, Function.update_of_ne h1]

lemma agree_symm {n : ℕ} {e : Pair n} {x y : Idx n} (h : AgreeOff e x y) : AgreeOff e y x :=
  fun k h1 h2 => (h k h1 h2).symm

lemma agree_trans {n : ℕ} {e : Pair n} {x y z : Idx n} (h : AgreeOff e x y) (h' : AgreeOff e y z) :
    AgreeOff e x z :=
  fun k h1 h2 => (h k h1 h2).trans (h' k h1 h2)

lemma agree_upd {n : ℕ} (e : Pair n) (x : Idx n) (u : Fin 2 × Fin 2) : AgreeOff e (upd e x u) x :=
  fun k h1 h2 => upd_other e x u k h1 h2

open Classical in
lemma sum_fiber {M : Type*} [AddCommMonoid M] {n : ℕ} (e : Pair n) (x : Idx n) (F : Idx n → M) :
    ∑ z, (if AgreeOff e z x then F z else 0) = ∑ u, F (upd e x u) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun z => (z e.1.1, z e.1.2)) (upd e x) ?_ ?_ ?_ ?_ ?_
  · intro z _; exact Finset.mem_univ _
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact agree_upd e x u
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    funext k
    by_cases h2 : k = e.1.2
    · subst h2; rw [upd_snd]
    by_cases h1 : k = e.1.1
    · subst h1; rw [upd_fst]
    rw [upd_other e x _ k h1 h2, hz k h1 h2]
  · intro u _
    simp only [upd_fst, upd_snd]
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    congr 1
    funext k
    by_cases h2 : k = e.1.2
    · subst h2; rw [upd_snd]
    by_cases h1 : k = e.1.1
    · subst h1; rw [upd_fst]
    rw [upd_other e x _ k h1 h2, hz k h1 h2]

lemma eq_of_agree {n : ℕ} {e : Pair n} {x y : Idx n} (h : AgreeOff e x y)
    (h1 : x e.1.1 = y e.1.1) (h2 : x e.1.2 = y e.1.2) : x = y := by
  funext k
  by_cases k2 : k = e.1.2
  · subst k2; exact h2
  by_cases k1 : k = e.1.1
  · subst k1; exact h1
  exact h k k1 k2

open Classical in
lemma embed2_orth {n : ℕ} (e : Pair n) (g : O4) :
    (embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))ᴴ *
      embed2 e (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = 1 := by
  have hg : star (g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) * g = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp g.2
  rw [Matrix.star_eq_conjTranspose] at hg
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, embed2_apply]
  by_cases hxy : AgreeOff e x y
  · have : ∀ z, (star (if AgreeOff e z x then (g : Matrix _ _ ℝ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)
          else 0) * if AgreeOff e z y then (g : Matrix _ _ ℝ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2)
          else 0) = if AgreeOff e z x then
            star ((g : Matrix _ _ ℝ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)) *
              (g : Matrix _ _ ℝ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2) else 0 := by
      intro z
      by_cases hz : AgreeOff e z x
      · rw [if_pos hz, if_pos (agree_trans hz hxy), if_pos hz]
      · rw [if_neg hz, if_neg hz, star_zero, zero_mul]
    simp_rw [this]
    rw [sum_fiber e x (fun z => star ((g : Matrix _ _ ℝ) (z e.1.1, z e.1.2) (x e.1.1, x e.1.2)) *
              (g : Matrix _ _ ℝ) (z e.1.1, z e.1.2) (y e.1.1, y e.1.2))]
    simp only [upd_fst, upd_snd]
    have h2 := congrFun (congrFun hg (x e.1.1, x e.1.2)) (y e.1.1, y e.1.2)
    rw [Matrix.mul_apply] at h2
    simp only [Matrix.conjTranspose_apply] at h2
    have hsum : ∑ u : Fin 2 × Fin 2, star ((g : Matrix _ _ ℝ) (u.1, u.2) (x e.1.1, x e.1.2)) *
        (g : Matrix _ _ ℝ) (u.1, u.2) (y e.1.1, y e.1.2) =
        ∑ u : Fin 2 × Fin 2, star ((g : Matrix _ _ ℝ) u (x e.1.1, x e.1.2)) *
        (g : Matrix _ _ ℝ) u (y e.1.1, y e.1.2) := rfl
    rw [hsum, h2]
    simp only [Matrix.one_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      apply h
      exact eq_of_agree hxy (congrArg Prod.fst h') (congrArg Prod.snd h')
  · have hne : x ≠ y := by
      rintro rfl; exact hxy (fun _ _ _ => rfl)
    rw [Matrix.one_apply, if_neg hne]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : AgreeOff e z x
    · rw [if_neg (fun h => hxy (agree_trans (agree_symm hz) h)), mul_zero]
    · rw [if_neg hz, star_zero, zero_mul]

lemma ogateMat_mem {n : ℕ} (G : OGate n) : ogateMat G ∈ Matrix.orthogonalGroup (Idx n) ℝ := by
  rw [Matrix.orthogonalGroup, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact embed2_orth G.1 G.2

lemma toE_mem_unitary {n : ℕ} {A : Matrix (Idx n) (Idx n) ℝ}
    (hA : A ∈ Matrix.unitaryGroup (Idx n) ℝ) :
    Matrix.toEuclideanCLM (n := Idx n) (𝕜 := ℝ) A ∈
      unitary (EuclideanSpace ℝ (Idx n) →L[ℝ] EuclideanSpace ℝ (Idx n)) := by
  rw [Unitary.mem_iff]
  have h1 : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  have h2 : A * star A = 1 := Matrix.mem_unitaryGroup_iff.mp hA
  constructor
  · rw [← map_star, ← map_mul, h1, map_one]
  · rw [← map_star, ← map_mul, h2, map_one]

lemma opNorm_orth_le {n : ℕ} {A : Matrix (Idx n) (Idx n) ℝ}
    (hA : A ∈ Matrix.unitaryGroup (Idx n) ℝ) : opNorm A ≤ 1 := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
  rw [Unitary.norm_map ⟨_, toE_mem_unitary hA⟩ v, one_mul]

lemma opNorm_mul_le {n : ℕ} (A B : Matrix (Idx n) (Idx n) ℝ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := by
  unfold opNorm
  rw [map_mul]
  exact norm_mul_le _ _

lemma opNorm_add_le {n : ℕ} (A B : Matrix (Idx n) (Idx n) ℝ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  rw [map_add]
  exact norm_add_le _ _

lemma opNorm_sub_le {n : ℕ} (A B : Matrix (Idx n) (Idx n) ℝ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  unfold opNorm
  rw [map_sub]
  exact norm_sub_le _ _

lemma opNorm_nonneg {n : ℕ} (A : Matrix (Idx n) (Idx n) ℝ) : 0 ≤ opNorm A := norm_nonneg _

lemma opNorm_one_le (n : ℕ) : opNorm (1 : Matrix (Idx n) (Idx n) ℝ) ≤ 1 :=
  opNorm_orth_le (one_mem _)

/-- Telescoping bound for products of norm-`≤ 1` factors. -/
lemma prefixProd_mem' {n r : ℕ} (W : Fin r → OGate n) :
    ∀ m : ℕ, prefixProd ogateMat W m ∈ Matrix.unitaryGroup (Idx n) ℝ
  | 0 => by simp [prefixProd]
  | m + 1 => by
    simp only [prefixProd]
    refine mul_mem ?_ (prefixProd_mem' W m)
    split_ifs
    · exact ogateMat_mem _
    · exact one_mem _

lemma tele {n r : ℕ} (W W' : Fin r → OGate n) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ : ∀ j, opNorm (ogateMat (W j) - ogateMat (W' j)) ≤ δ) :
    ∀ m : ℕ, opNorm (prefixProd ogateMat W m - prefixProd ogateMat W' m) ≤ m * δ := by
  intro m
  induction m with
  | zero => simp [prefixProd, opNorm]
  | succ m ih =>
    simp only [prefixProd]
    set s := (if h : m < r then ogateMat (W ⟨m, h⟩) else 1) with hs
    set s' := (if h : m < r then ogateMat (W' ⟨m, h⟩) else 1) with hs'
    have hsn : opNorm s ≤ 1 := by
      rw [hs]; split_ifs
      · exact opNorm_orth_le (ogateMat_mem _)
      · exact opNorm_one_le n
    have hss : opNorm (s - s') ≤ δ := by
      rw [hs, hs']; split_ifs with h
      · exact hδ _
      · simp [opNorm]; exact hδ0
    have hP' : opNorm (prefixProd ogateMat W' m) ≤ 1 :=
      opNorm_orth_le (prefixProd_mem' W' m)
    have e : s * prefixProd ogateMat W m - s' * prefixProd ogateMat W' m =
        s * (prefixProd ogateMat W m - prefixProd ogateMat W' m) +
          (s - s') * prefixProd ogateMat W' m := by
      rw [mul_sub, sub_mul]; abel
    rw [e]
    refine (opNorm_add_le _ _).trans ?_
    have t1 := opNorm_mul_le s (prefixProd ogateMat W m - prefixProd ogateMat W' m)
    have t2 := opNorm_mul_le (s - s') (prefixProd ogateMat W' m)
    have := opNorm_nonneg (prefixProd ogateMat W m - prefixProd ogateMat W' m)
    have := opNorm_nonneg (s - s')
    push_cast
    nlinarith


open Classical in
lemma count_agree {n : ℕ} (e : Pair n) (y : Idx n) :
    ∑ x : Idx n, (if AgreeOff e y x then (1 : ℝ) else 0) = 4 := by
  have : ∀ x, (if AgreeOff e y x then (1 : ℝ) else 0) = if AgreeOff e x y then (1 : ℝ) else 0 := by
    intro x
    by_cases h : AgreeOff e y x
    · rw [if_pos h, if_pos (agree_symm h)]
    · rw [if_neg h, if_neg (fun h' => h (agree_symm h'))]
  simp_rw [this]
  rw [sum_fiber e y (fun _ => (1 : ℝ))]
  simp

open Classical in
lemma mulVec_embed2 {n : ℕ} (e : Pair n) (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    (w : Idx n → ℝ) (x : Idx n) :
    (embed2 e D *ᵥ w) x = ∑ u, D (x e.1.1, x e.1.2) u * w (upd e x u) := by
  simp only [Matrix.mulVec, dotProduct, embed2_apply]
  have : ∀ y, (if AgreeOff e x y then D (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) else 0) * w y =
      if AgreeOff e y x then D (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) * w y else 0 := by
    intro y
    by_cases h : AgreeOff e x y
    · rw [if_pos h, if_pos (agree_symm h)]
    · rw [if_neg h, if_neg (fun h' => h (agree_symm h')), zero_mul]
  simp_rw [this]
  rw [sum_fiber e x (fun y => D (x e.1.1, x e.1.2) (y e.1.1, y e.1.2) * w y)]
  simp only [upd_fst, upd_snd]

open Classical in
lemma opNorm_embed2_le {n : ℕ} (e : Pair n) (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    opNorm (embed2 e D) ≤ 2 * Real.sqrt (∑ i, ∑ j, D i j ^ 2) := by
  unfold opNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  set w := WithLp.ofLp v with hw
  have hv : v = WithLp.toLp 2 w := rfl
  rw [hv, Matrix.toEuclideanCLM_toLp]
  set F := ∑ i, ∑ j, D i j ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hrow : ∀ i, ∑ u, D i u ^ 2 ≤ F := fun i =>
    Finset.single_le_sum (f := fun i => ∑ u, D i u ^ 2)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Finset.mem_univ i)
  have key : ∑ x, ((embed2 e D *ᵥ w) x) ^ 2 ≤ 4 * F * ∑ y, w y ^ 2 := by
    calc ∑ x, ((embed2 e D *ᵥ w) x) ^ 2
        = ∑ x, (∑ u, D (x e.1.1, x e.1.2) u * w (upd e x u)) ^ 2 := by
          simp_rw [mulVec_embed2]
      _ ≤ ∑ x, (∑ u, D (x e.1.1, x e.1.2) u ^ 2) * (∑ u, w (upd e x u) ^ 2) :=
          Finset.sum_le_sum (fun x _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      _ ≤ ∑ x, F * (∑ u, w (upd e x u) ^ 2) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hrow _)
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      _ = F * ∑ x, ∑ y, (if AgreeOff e y x then w y ^ 2 else 0) := by
          rw [← Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro x _
          rw [sum_fiber e x (fun y => w y ^ 2)]
      _ = F * ∑ y, w y ^ 2 * ∑ x, (if AgreeOff e y x then (1 : ℝ) else 0) := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> simp
      _ = 4 * F * ∑ y, w y ^ 2 := by
          simp_rw [count_agree]
          rw [← Finset.sum_mul]
          ring
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]
  have hw0 : 0 ≤ ∑ y, w y ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc Real.sqrt (∑ x, ((embed2 e D *ᵥ w) x) ^ 2)
      ≤ Real.sqrt (4 * F * ∑ y, w y ^ 2) := Real.sqrt_le_sqrt key
    _ = 2 * Real.sqrt F * Real.sqrt (∑ y, w y ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]


/-- Grid label of an orthogonal `4 × 4` matrix, entries rounded down to multiples of `1/K`. -/
noncomputable def lab (K : ℕ) (g : O4) : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Fin (2 * K + 1) :=
  fun i j => ⟨min (⌊((g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j + 1) * K⌋₊) (2 * K),
    by omega⟩

lemma entry_le_one (g : O4) (i j : Fin 2 × Fin 2) :
    |(g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j| ≤ 1 := by
  have := entry_norm_bound_of_unitary g.2 i j
  simpa [Real.norm_eq_abs] using this

lemma lab_close (K : ℕ) (hK : 0 < K) (g g' : O4) (h : lab K g = lab K g')
    (i j : Fin 2 × Fin 2) :
    |(g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j -
      (g' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j| ≤ 1 / K := by
  have h1 := congrArg Fin.val (congrFun (congrFun h i) j)
  simp only [lab] at h1
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have eg := entry_le_one g i j
  have eg' := entry_le_one g' i j
  rw [abs_le] at eg eg'
  set a := ((g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j + 1) * K with ha
  set b := ((g' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j + 1) * K with hb
  have ha0 : 0 ≤ a := by rw [ha]; nlinarith
  have hb0 : 0 ≤ b := by rw [hb]; nlinarith
  have ha2 : a ≤ 2 * K := by rw [ha]; nlinarith
  have hb2 : b ≤ 2 * K := by rw [hb]; nlinarith
  have hfa : ⌊a⌋₊ ≤ 2 * K := by
    have := Nat.floor_le ha0
    have : (⌊a⌋₊ : ℝ) ≤ 2 * K := by linarith
    exact_mod_cast this
  have hfb : ⌊b⌋₊ ≤ 2 * K := by
    have := Nat.floor_le hb0
    have : (⌊b⌋₊ : ℝ) ≤ 2 * K := by linarith
    exact_mod_cast this
  rw [min_eq_left hfa, min_eq_left hfb] at h1
  have fa1 := Nat.floor_le ha0
  have fa2 := Nat.lt_floor_add_one a
  have fb1 := Nat.floor_le hb0
  have fb2 := Nat.lt_floor_add_one b
  rw [h1] at fa1 fa2
  have hab : |a - b| < 1 := by rw [abs_lt]; constructor <;> linarith
  have : a - b = ((g : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j -
      (g' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j) * K := by rw [ha, hb]; ring
  rw [this, abs_mul, abs_of_pos hKR] at hab
  rw [le_div_iff₀ hKR]
  linarith

open Classical in
/-- A representative orthogonal matrix with a given label (identity if none). -/
noncomputable def pick (K : ℕ) (ℓ : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Fin (2 * K + 1)) : O4 :=
  if h : ∃ g : O4, lab K g = ℓ then Classical.choose h else 1

lemma lab_pick (K : ℕ) (g : O4) : lab K (pick K (lab K g)) = lab K g := by
  classical
  have h : ∃ g' : O4, lab K g' = lab K g := ⟨g, rfl⟩
  simp only [pick, dif_pos h]
  exact Classical.choose_spec h

open Classical in
noncomputable def netO (K : ℕ) : Finset O4 := Finset.univ.image (pick K)

lemma card_netO (K : ℕ) : (netO K).card ≤ (2 * K + 1) ^ 16 := by
  classical
  refine (Finset.card_image_le).trans ?_
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  ring_nf
  exact le_rfl

lemma embed2_sub {n : ℕ} (e : Pair n) (g g' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) :
    embed2 e g - embed2 e g' = embed2 e (g - g') := by
  classical
  ext x y
  simp only [Matrix.sub_apply, embed2_apply]
  split_ifs <;> simp

lemma gate_close {n : ℕ} (K : ℕ) (hK : 0 < K) (G : OGate n) :
    opNorm (ogateMat G - ogateMat (G.1, pick K (lab K G.2))) ≤ 8 / K := by
  unfold ogateMat
  rw [embed2_sub]
  change opNorm (embed2 G.1 ((G.2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) -
      ((pick K (lab K G.2) : O4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ))) ≤ 8 / K
  refine (opNorm_embed2_le _ _).trans ?_
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hent : ∀ i j, ((G.2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) -
      ((pick K (lab K G.2) : O4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) i j ^ 2 ≤
      (1 / K) ^ 2 := by
    intro i j
    rw [Matrix.sub_apply]
    have := lab_close K hK G.2 (pick K (lab K G.2)) (lab_pick K G.2).symm i j
    have h0 : 0 ≤ 1 / (K : ℝ) := by positivity
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hsum : ∑ i, ∑ j, ((G.2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) -
      ((pick K (lab K G.2) : O4) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) i j ^ 2 ≤
      16 * (1 / K) ^ 2 := by
    calc _ ≤ ∑ _i : Fin 2 × Fin 2, ∑ _j : Fin 2 × Fin 2, (1 / (K : ℝ)) ^ 2 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hent i j))
      _ = 16 * (1 / K) ^ 2 := by simp; ring
  have hs : Real.sqrt (16 * (1 / (K : ℝ)) ^ 2) = 4 / K := by
    rw [show (16 : ℝ) * (1 / K) ^ 2 = (4 / K) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have := Real.sqrt_le_sqrt hsum
  rw [hs] at this
  have h8 : (8 : ℝ) / K = 2 * (4 / K) := by ring
  rw [h8]
  linarith

open Classical in
/-- The net of circuit matrices: products of `r` gates with factors in `netO K`. -/
noncomputable def netC (n r K : ℕ) : Finset (Matrix (Idx n) (Idx n) ℝ) :=
  (Fintype.piFinset (fun _ : Fin r => (Finset.univ : Finset (Pair n)) ×ˢ netO K)).image
    (fun W' => prefixProd ogateMat W' r)

lemma card_netC (n r K : ℕ) :
    (netC n r K).card ≤ (Fintype.card (Pair n) * (2 * K + 1) ^ 16) ^ r := by
  classical
  refine (Finset.card_image_le).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_product, Finset.card_univ]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (card_netO K)) r

lemma approx_net {n : ℕ} (U : Matrix (Idx n) (Idx n) ℝ) (r : ℕ)
    (h : ApproxByO (1 / 4) U r) :
    ∃ V ∈ netC n r (32 * (r + 1)), opNorm (U - V) ≤ 1 / 2 := by
  classical
  obtain ⟨W, hW⟩ := h
  set K := 32 * (r + 1) with hK
  have hK0 : 0 < K := by omega
  set W' : Fin r → OGate n := fun j => ((W j).1, pick K (lab K (W j).2)) with hW'
  refine ⟨prefixProd ogateMat W' r, ?_, ?_⟩
  · unfold netC
    refine Finset.mem_image.mpr ⟨W', ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j
    simp only [hW', Finset.mem_product, Finset.mem_univ, true_and, netO]
    exact Finset.mem_image.mpr ⟨lab K (W j).2, Finset.mem_univ _, rfl⟩
  · have hKR : (0 : ℝ) < K := by exact_mod_cast hK0
    have ht := tele W W' (8 / K) (by positivity) (fun j => gate_close K hK0 (W j)) r
    have hrK : (r : ℝ) * (8 / K) ≤ 1 / 4 := by
      rw [hK]; push_cast
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have e : U - prefixProd ogateMat W' r = (U - prefixProd ogateMat W r) +
        (prefixProd ogateMat W r - prefixProd ogateMat W' r) := by abel
    rw [e]
    refine (opNorm_add_le _ _).trans ?_
    linarith

lemma exists_approx {n : ℕ} (U : Matrix (Idx n) (Idx n) ℝ) (x : ℝ) (hx : 0 ≤ x)
    (h : (complexityO (1 / 4) U : ℝ≥0∞) ≤ ENNReal.ofReal x) :
    ∃ r : ℕ, r ≤ ⌊x⌋₊ ∧ ApproxByO (1 / 4) U r := by
  by_contra hne
  push_neg at hne
  have hlow : ((⌊x⌋₊ + 1 : ℕ) : ℕ∞) ≤ complexityO (1 / 4) U := by
    unfold complexityO
    refine le_iInf₂ (fun r hr => ?_)
    by_contra hlt
    push_neg at hlt
    have : r ≤ ⌊x⌋₊ := by
      have : r < ⌊x⌋₊ + 1 := by exact_mod_cast hlt
      omega
    exact hne r this hr
  have h2 : ((((⌊x⌋₊ + 1 : ℕ) : ℕ∞)) : ℝ≥0∞) ≤ ENNReal.ofReal x :=
    le_trans (ENat.toENNReal_le.mpr hlow) h
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hx] at h2
  have := Nat.lt_floor_add_one x
  push_cast at h2
  linarith

end KC
end OneGateComplexity

namespace OneGateComplexity

open KC in
theorem kac_cx : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T →
    (T : ℝ) ≤ c₀ * 2 ^ n →
      (kacLaw n T).real
          {ω | (complexityO (1 / 4) (kacU ω) : ℝ≥0∞) ≤
            ENNReal.ofReal (c * T / (Real.log n + Real.log T))} ≤
        Real.exp (-(a * T)) := by
  classical
  obtain ⟨c₀, hc₀, a, ha, hsb⟩ := kac_main
  set c := min (a / 290) (1 / 2) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by norm_num)
  refine ⟨min c₀ (1 / 2), lt_min hc₀ (by norm_num), c, hcpos, a / 2, by positivity, ?_⟩
  intro n T hT hTn
  have hTR : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have hTn' : (T : ℝ) ≤ c₀ * 2 ^ n :=
    hTn.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hTn2 : (T : ℝ) ≤ 1 / 2 * 2 ^ n :=
    hTn.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  have hn2 : 2 ≤ n := by
    by_contra h
    push_neg at h
    interval_cases n <;> norm_num at hTn2 <;> linarith
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have : Nonempty (CoordPair n) := by
    refine ⟨⟨((fun _ => 0), (fun _ => 1)), ?_⟩⟩
    intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogn2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlogT2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hTR
  set L := Real.log n + Real.log T with hL
  have hLpos : 1 < L := by linarith
  set x := c * T / L with hx
  have hx0 : 0 ≤ x := by positivity
  set R := ⌊x⌋₊ with hR
  have hRx : (R : ℝ) ≤ x := Nat.floor_le hx0
  have hxcT : x ≤ c * T := by
    rw [hx, div_le_iff₀ (by linarith)]
    have : 0 ≤ c * T := by positivity
    nlinarith
  have hRT : (R : ℝ) ≤ T / 2 := by
    have : c * T ≤ 1 / 2 * T := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    linarith
  have hRL : (R : ℝ) * L ≤ c * T := by
    have := mul_le_mul_of_nonneg_right hRx (by linarith : (0 : ℝ) ≤ L)
    rw [hx, div_mul_cancel₀ _ (by linarith)] at this
    exact this
  set M : ℕ := (n ^ 2 * (64 * R + 65) ^ 16) ^ R with hM
  set S : Matrix (Idx n) (Idx n) ℝ → Set (Fin T → CoordPair n × Angle) :=
    fun V => {ω | opNorm (kacU ω - V) ≤ 1 / 2} with hS
  have hsub : {ω : Fin T → CoordPair n × Angle | (complexityO (1 / 4) (kacU ω) : ℝ≥0∞) ≤
      ENNReal.ofReal x} ⊆ ⋃ r ∈ Finset.range (R + 1), ⋃ V ∈ netC n r (32 * (r + 1)), S V := by
    intro ω hω
    obtain ⟨r, hr, hap⟩ := exists_approx (kacU ω) x hx0 hω
    obtain ⟨V, hV, hVn⟩ := approx_net (kacU ω) r hap
    simp only [Set.mem_iUnion]
    exact ⟨r, Finset.mem_range.mpr (by omega), V, hV, hVn⟩
  have hfin : IsProbabilityMeasure (kacLaw n T) := by unfold kacLaw; infer_instance
  have hSV : ∀ V, (kacLaw n T) (S V) ≤ ENNReal.ofReal (Real.exp (-(a * T))) := by
    intro V
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hsb n T hT hTn' V)
  have hcard : ∀ r ∈ Finset.range (R + 1), (netC n r (32 * (r + 1))).card ≤ M := by
    intro r hr
    have hr' : r ≤ R := by have := Finset.mem_range.mp hr; omega
    refine (card_netC n r _).trans ?_
    have hP : Fintype.card (Pair n) ≤ n ^ 2 := by
      have := Fintype.card_subtype_le (fun e : Fin n × Fin n => e.1 < e.2)
      simp only [Fintype.card_prod, Fintype.card_fin] at this
      rw [sq]; exact this
    calc (Fintype.card (Pair n) * (2 * (32 * (r + 1)) + 1) ^ 16) ^ r
        ≤ (n ^ 2 * (64 * R + 65) ^ 16) ^ r := by
          apply Nat.pow_le_pow_left
          apply Nat.mul_le_mul hP
          apply Nat.pow_le_pow_left
          omega
      _ ≤ M := by
          rw [hM]
          apply Nat.pow_le_pow_right
          · exact Nat.one_le_iff_ne_zero.mpr (by positivity)
          · exact hr'
  have hmeas : (kacLaw n T) {ω : Fin T → CoordPair n × Angle |
      (complexityO (1 / 4) (kacU ω) : ℝ≥0∞) ≤ ENNReal.ofReal x} ≤
      ENNReal.ofReal (((R + 1 : ℕ) : ℝ) * (M : ℝ) * Real.exp (-(a * T))) := by
    calc _ ≤ (kacLaw n T) (⋃ r ∈ Finset.range (R + 1), ⋃ V ∈ netC n r (32 * (r + 1)), S V) :=
          measure_mono hsub
      _ ≤ ∑ r ∈ Finset.range (R + 1), (kacLaw n T) (⋃ V ∈ netC n r (32 * (r + 1)), S V) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ V ∈ netC n r (32 * (r + 1)), (kacLaw n T) (S V) :=
          Finset.sum_le_sum (fun r _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ r ∈ Finset.range (R + 1), ∑ _V ∈ netC n r (32 * (r + 1)),
            ENNReal.ofReal (Real.exp (-(a * T))) :=
          Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun V _ => hSV V))
      _ ≤ ∑ _r ∈ Finset.range (R + 1), (M : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(a * T))) := by
          apply Finset.sum_le_sum
          intro r hr
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast hcard r hr
      _ = ENNReal.ofReal (((R + 1 : ℕ) : ℝ) * (M : ℝ) * Real.exp (-(a * T))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            mul_assoc]
  have hreal : (kacLaw n T).real {ω : Fin T → CoordPair n × Angle |
      (complexityO (1 / 4) (kacU ω) : ℝ≥0∞) ≤ ENNReal.ofReal x} ≤
      ((R + 1 : ℕ) : ℝ) * (M : ℝ) * Real.exp (-(a * T)) := by
    have := ENNReal.toReal_mono (by finiteness) hmeas
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  refine hreal.trans ?_
  -- the counting estimate
  have hR1 : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have : 0 < M := by
      rw [hM]; positivity
    exact_mod_cast this
  have hlogR : Real.log ((R + 1 : ℕ) : ℝ) ≤ R := by
    have := Real.log_le_sub_one_of_pos hR1
    push_cast at this ⊢
    linarith
  have h129 : ((64 * R + 65 : ℕ) : ℝ) ≤ (T : ℝ) ^ 9 := by
    push_cast
    have h1 : (64 : ℝ) * R + 65 ≤ 129 * T := by nlinarith
    have h2 : (129 : ℝ) * T ≤ T ^ 9 := by
      have : (256 : ℝ) ≤ T ^ 8 := by
        have := pow_le_pow_left₀ (by norm_num) hTR 8
        norm_num at this; linarith
      nlinarith
    linarith
  have hlog64 : Real.log ((64 * R + 65 : ℕ) : ℝ) ≤ 9 * Real.log T := by
    have hpos : (0 : ℝ) < ((64 * R + 65 : ℕ) : ℝ) := by positivity
    calc Real.log ((64 * R + 65 : ℕ) : ℝ) ≤ Real.log ((T : ℝ) ^ 9) :=
          Real.log_le_log hpos h129
      _ = 9 * Real.log T := by rw [Real.log_pow]; norm_num
  have hlogM : Real.log (M : ℝ) = R * (2 * Real.log n + 16 * Real.log ((64 * R + 65 : ℕ) : ℝ)) := by
    rw [hM]
    push_cast
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlogtot : Real.log (((R + 1 : ℕ) : ℝ) * (M : ℝ)) ≤ a / 2 * T := by
    rw [Real.log_mul hR1.ne' hMpos.ne', hlogM]
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    have h1 : (R : ℝ) * (2 * Real.log n + 16 * Real.log ((64 * R + 65 : ℕ) : ℝ)) ≤
        144 * (R * L) := by
      have := mul_le_mul_of_nonneg_left hlog64 hR0
      rw [hL]
      nlinarith
    have hc1 : c ≤ a / 290 := min_le_left _ _
    have h2 : (R : ℝ) ≤ c * T := by
      have : (R : ℝ) * 1 ≤ R * L := mul_le_mul_of_nonneg_left hLpos.le hR0
      linarith
    have h3 : c * T ≤ a / 290 * T := mul_le_mul_of_nonneg_right hc1 (by positivity)
    linarith
  have hprod : ((R + 1 : ℕ) : ℝ) * (M : ℝ) ≤ Real.exp (a / 2 * T) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < ((R + 1 : ℕ) : ℝ) * (M : ℝ))]
    exact Real.exp_le_exp.mpr hlogtot
  calc ((R + 1 : ℕ) : ℝ) * (M : ℝ) * Real.exp (-(a * T))
      ≤ Real.exp (a / 2 * T) * Real.exp (-(a * T)) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = Real.exp (-(a / 2 * T)) := by rw [← Real.exp_add]; ring_nf

end OneGateComplexity

open OneGateComplexity

/-- Kac complexity bound (arXiv:2609.17457v1, Section 6, p. 21). -/
theorem solution :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T →
      (T : ℝ) ≤ c₀ * 2 ^ n →
        (kacLaw n T).real
            {ω | (complexityO (1 / 4) (kacU ω) : ℝ≥0∞) ≤
              ENNReal.ofReal (c * T / (Real.log n + Real.log T))} ≤
          Real.exp (-(a * T)) := kac_cx
