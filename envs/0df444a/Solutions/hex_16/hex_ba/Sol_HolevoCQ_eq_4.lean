-- Prove2me | solution 1 for HolevoCQ.eq_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-15T19:06:23.619944+00:00
-- url     : https://prove2.me/submissions/c9d26003-7de4-4d5c-87ec-0825c8d44954

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_f2.hex_fa.Def_HolevoCQ_capacity
import Definitions.hex_e7.hex_66.Def_HolevoCQ_minError
import Theorems.hex_91.hex_8c.Thm_HolevoCQ_superadditive_limit
import Theorems.hex_a4.hex_19.Thm_HolevoCQ_capacity_le_entropy_bound
import Theorems.hex_bb.hex_aa.Thm_HolevoCQ_eq_19

open Filter Topology QAlgorithms HolevoCQ
open scoped Matrix Kronecker ComplexOrder

private lemma posSemidef_wordState {A D : Type} [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, (S i).PosSemidef) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).PosSemidef := by
  induction n with
  | zero =>
    have h1 : wordState S 0 u = 1 := by
      ext a b
      have hab : a = b := Subsingleton.elim a b
      subst hab
      simp [wordState]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (Fin (n + 1) → D) ≃ D × (Fin n → D) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by ext i; cases i using Fin.cases <;> rfl
        right_inv := fun ⟨x, f⟩ => by ext <;> rfl }
    have hkron : (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).PosSemidef :=
      (hS (u 0)).kronecker (ih (fun i => u i.succ))
    have hEq : wordState S (n + 1) u =
        (S (u 0) ⊗ₖ wordState S n (fun i => u i.succ)).submatrix e e := by
      ext a b
      simp [wordState, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e, Fin.prod_univ_succ]
    rw [hEq]
    exact hkron.submatrix e

private lemma trace_wordState {A D : Type} [Fintype D]
    (S : A → Matrix D D ℂ) (hTr : ∀ i, (S i).trace = 1) (n : ℕ) (u : Fin n → A) :
    (wordState S n u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, wordState, Matrix.of_apply]
  rw [(Fintype.prod_sum (fun (l : Fin n) (d : D) => S (u l) d d)).symm]
  exact Finset.prod_eq_one fun l _ => hTr (u l)

private lemma trace_mul_re_nonneg_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {M ρ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (M * ρ).trace.re := by
  have hMh : M.IsHermitian := hM.isHermitian
  set U : Matrix ι ι ℂ := (hMh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hMspec : M = U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def, RCLike.ofReal_real_eq_id] using
      hMh.spectral_theorem
  have htrace_eq : (M * ρ).trace =
      (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
    calc (M * ρ).trace
        = ((U * Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * Uᴴ) * ρ).trace :=
          congrArg (fun X => (X * ρ).trace) hMspec
      _ = (U * (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ) * U).trace :=
          Matrix.trace_mul_comm _ _
      _ = (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace := by
          simp only [Matrix.mul_assoc]
  rw [htrace_eq]
  have htr : (Matrix.diagonal (fun i => (hMh.eigenvalues i : ℂ)) * (Uᴴ * ρ * U)).trace =
      ∑ i, (hMh.eigenvalues i : ℂ) * (Uᴴ * ρ * U) i i := by
    simp [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have heig : 0 ≤ hMh.eigenvalues i := hM.eigenvalues_nonneg i
  have hconj : (Uᴴ * ρ * U).PosSemidef := hρ.conjTranspose_mul_mul_same U
  have hdiag : (0 : ℂ) ≤ (Uᴴ * ρ * U) i i := hconj.diag_nonneg
  have hdiag_re : 0 ≤ ((Uᴴ * ρ * U) i i).re := (Complex.le_def.mp hdiag).1
  simpa [Complex.mul_re] using mul_nonneg heig hdiag_re

private lemma posSemidef_sum {ι α : Type} [Fintype ι] [DecidableEq α]
    (s : Finset α) (f : α → Matrix ι ι ℂ) (hf : ∀ a ∈ s, (f a).PosSemidef) :
    (∑ a ∈ s, f a).PosSemidef := by
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma avgError_nonneg_of_isSubPOVM {A D : Type} [Fintype D] [DecidableEq D] {n N : ℕ}
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i))
    (c : Fin N → Fin n → A) (X : Fin N → Matrix (Fin n → D) (Fin n → D) ℂ)
    (hX : IsSubPOVM X) :
    0 ≤ avgError (fun k => wordState S n (c k)) X := by
  unfold avgError
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  have hsub : (1 - X k).PosSemidef := by
    have hEq : (1 : Matrix (Fin n → D) (Fin n → D) ℂ) - X k =
        (1 - ∑ j : Fin N, X j) + ∑ j ∈ Finset.univ.erase k, X j := by
      have hsum : ∑ j : Fin N, X j = X k + ∑ j ∈ Finset.univ.erase k, X j :=
        (Finset.add_sum_erase Finset.univ X (Finset.mem_univ k)).symm
      rw [hsum]
      abel
    rw [hEq]
    exact hX.2.add (posSemidef_sum _ X fun j _ => hX.1 j)
  have hws : (wordState S n (c k)).PosSemidef :=
    posSemidef_wordState S (fun i => (hS i).1) n (c k)
  have htr1 : (wordState S n (c k)).trace = 1 :=
    trace_wordState S (fun i => (hS i).2) n (c k)
  have hnn : 0 ≤ ((1 - X k) * wordState S n (c k)).trace.re :=
    trace_mul_re_nonneg_of_posSemidef hsub hws
  have hdiff : ((1 - X k) * wordState S n (c k)).trace.re =
      1 - effectProb (X k) (wordState S n (c k)) := by
    simp [effectProb, sub_mul, Matrix.trace_sub, htr1]
  linarith

private lemma minError_nonneg {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (n N : ℕ) :
    0 ≤ minError S n N := by
  apply Real.sInf_nonneg
  rintro e ⟨c, X, hX, rfl⟩
  exact avgError_nonneg_of_isSubPOVM S hS c X hX

private lemma mutualInfoBits_le_card_div_log2 {α β : Type*} [Fintype α] [Fintype β]
    (P : α × β → ℝ) (hP0 : ∀ p, 0 ≤ P p) :
    mutualInfoBits P ≤ (Fintype.card α : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold mutualInfoBits
  calc ∑ a, ∑ b, P (a, b) * Real.logb 2 (P (a, b) / ((∑ b', P (a, b')) * (∑ a', P (a', b))))
      ≤ ∑ a : α, (1 / Real.log 2) := by
        refine Finset.sum_le_sum fun a _ => ?_
        set pX : ℝ := ∑ b', P (a, b')
        have hpX0 : 0 ≤ pX := Finset.sum_nonneg fun b' _ => hP0 (a, b')
        have hstep : ∑ b, P (a, b) * Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b))) ≤
            ∑ b, -(P (a, b) * Real.logb 2 pX) := by
          refine Finset.sum_le_sum fun b _ => ?_
          by_cases h0 : P (a, b) = 0
          · simp [h0]
          · have hp : 0 < P (a, b) := lt_of_le_of_ne (hP0 (a, b)) (Ne.symm h0)
            have hpX : 0 < pX := lt_of_lt_of_le hp
              (Finset.single_le_sum (fun b' _ => hP0 (a, b')) (Finset.mem_univ b))
            have hpY : 0 < ∑ a', P (a', b) := lt_of_lt_of_le hp
              (Finset.single_le_sum (fun a' _ => hP0 (a', b)) (Finset.mem_univ a))
            have hle : P (a, b) ≤ ∑ a', P (a', b) :=
              Finset.single_le_sum (fun a' _ => hP0 (a', b)) (Finset.mem_univ a)
            have hdiv : P (a, b) / (pX * ∑ a', P (a', b)) ≤ pX⁻¹ := by
              rw [div_le_iff₀ (mul_pos hpX hpY)]
              calc P (a, b) ≤ ∑ a', P (a', b) := hle
                _ = pX⁻¹ * (pX * ∑ a', P (a', b)) := by field_simp [hpX.ne']
            have hlog : Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b))) ≤ -Real.logb 2 pX := by
              calc Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b)))
                  ≤ Real.logb 2 pX⁻¹ :=
                    Real.logb_le_logb_of_le (by norm_num)
                      (div_pos hp (mul_pos hpX hpY)) hdiv
                _ = -Real.logb 2 pX := by rw [Real.logb_inv]
            nlinarith [mul_le_mul_of_nonneg_left hlog hp.le]
        calc ∑ b, P (a, b) * Real.logb 2 (P (a, b) / (pX * ∑ a', P (a', b)))
            ≤ ∑ b, -(P (a, b) * Real.logb 2 pX) := hstep
          _ = -(pX * Real.logb 2 pX) := by
              rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
          _ ≤ 1 / Real.log 2 := by
              rw [Real.logb, ← mul_div_assoc, ← neg_div]
              refine div_le_div_of_nonneg_right ?_ hlog2.le
              by_cases hz : pX = 0
              · simp [hz]
              · have hpXpos : 0 < pX := lt_of_le_of_ne hpX0 (Ne.symm hz)
                have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpXpos)
                rw [Real.log_inv] at hinv
                have hmul := mul_le_mul_of_nonneg_left hinv hpX0
                rw [mul_sub, mul_inv_cancel₀ hz, mul_one] at hmul
                linarith
    _ = (Fintype.card α : ℝ) / Real.log 2 := by
        simp [div_eq_mul_inv]

private lemma bddAbove_blockCap_set {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (n : ℕ) :
    BddAbove {v : ℝ | ∃ π ∈ stdSimplex ℝ (Fin n → A), ∃ m : ℕ,
      ∃ X : Fin m → Matrix (Fin n → D) (Fin n → D) ℂ,
      IsPOVM X ∧ v = shannonInfo (wordState S n) π X} := by
  refine ⟨(Fintype.card (Fin n → A) : ℝ) / Real.log 2, ?_⟩
  rintro v ⟨π, hπ, m, X, hX, rfl⟩
  unfold shannonInfo
  refine mutualInfoBits_le_card_div_log2 _ fun p => ?_
  exact mul_nonneg (hπ.1 p.1)
    (trace_mul_re_nonneg_of_posSemidef (hX.1 p.2) (posSemidef_wordState S (fun i => (hS i).1) n p.1))

private lemma blockCap_nonneg {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D]
    [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (n : ℕ) :
    0 ≤ blockCap S n := by
  let u₀ : Fin n → A := fun _ => Classical.arbitrary A
  let π : (Fin n → A) → ℝ := fun u => if u = u₀ then 1 else 0
  have hπ : π ∈ stdSimplex ℝ (Fin n → A) := by
    refine ⟨fun u => by dsimp [π]; split_ifs <;> norm_num, ?_⟩
    simp [π]
  let X : Fin 1 → Matrix (Fin n → D) (Fin n → D) ℂ := fun _ => 1
  have hX : IsPOVM X := ⟨fun _ => Matrix.PosSemidef.one, by simp [X]⟩
  have hinfo : shannonInfo (wordState S n) π X = 0 := by
    unfold shannonInfo mutualInfoBits
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun b _ => ?_
    have hprob : ∀ (b' : Fin 1) (w : Fin n → A), effectProb (X b') (wordState S n w) = 1 :=
      fun _ w => by simp [effectProb, X, trace_wordState S (fun i => (hS i).2) n w]
    simp only [hprob, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
    have hsum : ∑ a' : Fin n → A, π a' = 1 := hπ.2
    rw [hsum, mul_one]
    by_cases hu : π u = 0
    · simp [hu]
    · rw [div_self hu, Real.logb_one, mul_zero]
  have hmem : (0 : ℝ) ∈ {v : ℝ | ∃ π ∈ stdSimplex ℝ (Fin n → A), ∃ m : ℕ,
      ∃ X : Fin m → Matrix (Fin n → D) (Fin n → D) ℂ,
      IsPOVM X ∧ v = shannonInfo (wordState S n) π X} :=
    ⟨π, hπ, 1, X, hX, hinfo.symm⟩
  exact le_csSup (bddAbove_blockCap_set S hS n) hmem

private lemma fano_mutualInfoBits {N : ℕ} (hN : 1 ≤ N)
    (q : Fin N → Fin (N + 1) → ℝ)
    (hq0 : ∀ k y, 0 ≤ q k y) (hq1 : ∀ k, ∑ y, q k y = 1) :
    let P : Fin N × Fin (N + 1) → ℝ := fun ky => (1 / (N : ℝ)) * q ky.1 ky.2
    let p : ℝ := (1 / (N : ℝ)) * ∑ k : Fin N, (1 - q k (Fin.castSucc k))
    (1 - p) * Real.logb 2 (N : ℝ) - 1 ≤ mutualInfoBits P := by
  intro P p
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP0 : ∀ k y, 0 ≤ P (k, y) := fun k y => mul_nonneg (by positivity) (hq0 k y)
  have hpX : ∀ k : Fin N, ∑ y : Fin (N + 1), P (k, y) = 1 / (N : ℝ) := fun k => by
    simp only [P, ← Finset.mul_sum, hq1 k, mul_one]
  set pY : Fin (N + 1) → ℝ := fun y => ∑ k : Fin N, P (k, y)
  have hpY0 : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun k _ => hP0 k y
  have hsumP : ∑ k : Fin N, ∑ y : Fin (N + 1), P (k, y) = 1 := by
    simp only [hpX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNpos.ne']
  have hsumpY : ∑ y : Fin (N + 1), pY y = 1 := by
    simp only [pY]
    rw [Finset.sum_comm]
    exact hsumP
  have hp_eq : ∑ k : Fin N, ∑ y : Fin (N + 1),
      (if y = Fin.castSucc k then (0 : ℝ) else P (k, y)) = p := by
    have hinner : ∀ k : Fin N,
        ∑ y : Fin (N + 1), (if y = Fin.castSucc k then (0 : ℝ) else P (k, y)) =
          (1 / (N : ℝ)) * (1 - q k (Fin.castSucc k)) := fun k => by
      have hsplit : ∑ y : Fin (N + 1), P (k, y) =
          P (k, Fin.castSucc k) +
            ∑ y : Fin (N + 1), (if y = Fin.castSucc k then (0 : ℝ) else P (k, y)) := by
        have h1 : ∀ y : Fin (N + 1), P (k, y) =
            (if y = Fin.castSucc k then P (k, y) else 0) +
              (if y = Fin.castSucc k then 0 else P (k, y)) := fun y => by
          split_ifs <;> ring
        calc ∑ y, P (k, y)
            = ∑ y, ((if y = Fin.castSucc k then P (k, y) else 0) +
                (if y = Fin.castSucc k then 0 else P (k, y))) :=
              Finset.sum_congr rfl fun y _ => h1 y
          _ = (∑ y, if y = Fin.castSucc k then P (k, y) else 0) +
                ∑ y, if y = Fin.castSucc k then 0 else P (k, y) := Finset.sum_add_distrib
          _ = P (k, Fin.castSucc k) +
                ∑ y, if y = Fin.castSucc k then 0 else P (k, y) := by
              simp
      have h2 := hpX k
      simp only [P] at hsplit ⊢
      linarith
    simp only [hinner, ← Finset.mul_sum, p]
  set w : Fin N → Fin (N + 1) → ℝ := fun k y =>
    if y = Fin.castSucc k then (1 / 2) * pY y else (1 / (2 * (N : ℝ))) * pY y
  have hw0 : ∀ k y, 0 ≤ w k y := fun k y => by
    dsimp [w]
    split_ifs <;> exact mul_nonneg (by positivity) (hpY0 y)
  have hsumw : ∑ k : Fin N, ∑ y : Fin (N + 1), w k y ≤ 1 := by
    have hsplit : ∀ k y, w k y =
        (if y = Fin.castSucc k then (1 / 2) * pY y else 0) +
          (if y = Fin.castSucc k then 0 else (1 / (2 * (N : ℝ))) * pY y) := fun k y => by
      dsimp [w]; split_ifs <;> ring
    have h1 : ∑ k : Fin N, ∑ y : Fin (N + 1),
        (if y = Fin.castSucc k then (1 / 2) * pY y else 0) ≤ 1 / 2 := by
      have hsimp : ∑ k : Fin N, ∑ y : Fin (N + 1),
          (if y = Fin.castSucc k then (1 / 2) * pY y else 0) =
          (1 / 2) * ∑ k : Fin N, pY (Fin.castSucc k) := by
        simp [Finset.mul_sum]
      rw [hsimp]
      have hcast : ∑ k : Fin N, pY (Fin.castSucc k) ≤ ∑ y : Fin (N + 1), pY y := by
        rw [Fin.sum_univ_castSucc]
        linarith [hpY0 (Fin.last N)]
      linarith [hsumpY]
    have h2 : ∑ k : Fin N, ∑ y : Fin (N + 1),
        (if y = Fin.castSucc k then (0 : ℝ) else (1 / (2 * (N : ℝ))) * pY y) ≤ 1 / 2 := by
      calc ∑ k : Fin N, ∑ y : Fin (N + 1),
              (if y = Fin.castSucc k then (0 : ℝ) else (1 / (2 * (N : ℝ))) * pY y)
          ≤ ∑ k : Fin N, ∑ y : Fin (N + 1), (1 / (2 * (N : ℝ))) * pY y := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y _ => ?_
            split_ifs
            · exact mul_nonneg (by positivity) (hpY0 y)
            · exact le_rfl
        _ = ∑ _k : Fin N, (1 / (2 * (N : ℝ))) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, hsumpY, mul_one]
        _ = 1 / 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
    calc ∑ k : Fin N, ∑ y : Fin (N + 1), w k y
        = (∑ k : Fin N, ∑ y : Fin (N + 1),
            if y = Fin.castSucc k then (1 / 2) * pY y else 0) +
          (∑ k : Fin N, ∑ y : Fin (N + 1),
            if y = Fin.castSucc k then 0 else (1 / (2 * (N : ℝ))) * pY y) := by
          simp_rw [hsplit, Finset.sum_add_distrib]
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h1 h2
      _ = 1 := by norm_num
  -- Pointwise log-sum inequality using log x ≤ x - 1
  have hpt : ∀ k : Fin N, ∀ y : Fin (N + 1),
      P (k, y) * Real.log (pY y / P (k, y)) - P (k, y) * Real.log 2 -
        (if y = Fin.castSucc k then (0 : ℝ) else P (k, y) * Real.log (N : ℝ)) ≤
      w k y - P (k, y) := fun k y => by
    by_cases hPzero : P (k, y) = 0
    · simp only [hPzero, zero_mul, sub_zero, ite_self, sub_self]
      exact hw0 k y
    · have hPpos : 0 < P (k, y) := lt_of_le_of_ne (hP0 k y) (Ne.symm hPzero)
      have hpYpos : 0 < pY y := lt_of_lt_of_le hPpos
        (Finset.single_le_sum (fun k' _ => hP0 k' y) (Finset.mem_univ k))
      have hwpos : 0 < w k y := by
        dsimp [w]; split_ifs <;> positivity
      have hlog_ineq : P (k, y) * Real.log (w k y / P (k, y)) ≤ w k y - P (k, y) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hwpos hPpos)
        have hmul := mul_le_mul_of_nonneg_left h hPpos.le
        have hrhs : P (k, y) * (w k y / P (k, y) - 1) = w k y - P (k, y) := by
          field_simp [hPpos.ne']
        linarith
      have hlog_eq : P (k, y) * Real.log (w k y / P (k, y)) =
          P (k, y) * Real.log (pY y / P (k, y)) - P (k, y) * Real.log 2 -
            (if y = Fin.castSucc k then (0 : ℝ) else P (k, y) * Real.log (N : ℝ)) := by
        dsimp [w]
        split_ifs with hky
        · have hdiv : (1 / 2) * pY y / P (k, y) = (pY y / P (k, y)) / 2 := by ring
          rw [hdiv, Real.log_div (div_pos hpYpos hPpos).ne' (by norm_num)]
          ring
        · have hdiv : (1 / (2 * (N : ℝ))) * pY y / P (k, y) =
              (pY y / P (k, y)) / (2 * (N : ℝ)) := by ring
          rw [hdiv, Real.log_div (div_pos hpYpos hPpos).ne' (by positivity),
            Real.log_mul (by norm_num) hNpos.ne']
          ring
      linarith
  have hcond_bound : ∑ k : Fin N, ∑ y : Fin (N + 1), P (k, y) * Real.log (pY y / P (k, y)) ≤
      Real.log 2 + p * Real.log (N : ℝ) := by
    have hsum_pt :
        ∑ k : Fin N, ∑ y : Fin (N + 1),
          (P (k, y) * Real.log (pY y / P (k, y)) - P (k, y) * Real.log 2 -
            (if y = Fin.castSucc k then (0 : ℝ) else P (k, y) * Real.log (N : ℝ))) ≤
        ∑ k : Fin N, ∑ y : Fin (N + 1), (w k y - P (k, y)) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun y _ => hpt k y
    have hterm2 : ∑ k : Fin N, ∑ y : Fin (N + 1), P (k, y) * Real.log 2 = Real.log 2 := by
      simp_rw [← Finset.sum_mul, hsumP, one_mul]
    have hterm3 : ∑ k : Fin N, ∑ y : Fin (N + 1),
        (if y = Fin.castSucc k then (0 : ℝ) else P (k, y) * Real.log (N : ℝ)) =
        p * Real.log (N : ℝ) := by
      have hrew : ∀ k y, (if y = Fin.castSucc k then (0 : ℝ) else P (k, y) * Real.log (N : ℝ)) =
          (if y = Fin.castSucc k then (0 : ℝ) else P (k, y)) * Real.log (N : ℝ) := fun k y => by
        split_ifs <;> ring
      simp_rw [hrew, ← Finset.sum_mul, hp_eq]
    simp_rw [Finset.sum_sub_distrib] at hsum_pt
    linarith [hterm2, hterm3, hsumw, hsumP]
  -- Rewrite mutualInfoBits P in terms of the conditional entropy sum
  have hMI_eq : mutualInfoBits P =
      Real.logb 2 (N : ℝ) -
        (∑ k : Fin N, ∑ y : Fin (N + 1), P (k, y) * Real.log (pY y / P (k, y))) / Real.log 2 := by
    have hterm : ∀ k : Fin N, ∀ y : Fin (N + 1),
        P (k, y) * Real.logb 2 (P (k, y) / ((∑ y', P (k, y')) * (∑ k', P (k', y)))) =
        P (k, y) * Real.logb 2 (N : ℝ) -
          (P (k, y) * Real.log (pY y / P (k, y))) / Real.log 2 := fun k y => by
      rw [hpX k]
      change P (k, y) * Real.logb 2 (P (k, y) / ((1 / (N : ℝ)) * pY y)) = _
      by_cases hPzero : P (k, y) = 0
      · simp [hPzero]
      · have hPpos : 0 < P (k, y) := lt_of_le_of_ne (hP0 k y) (Ne.symm hPzero)
        have hpYpos : 0 < pY y := lt_of_lt_of_le hPpos
          (Finset.single_le_sum (fun k' _ => hP0 k' y) (Finset.mem_univ k))
        have harg : P (k, y) / ((1 / (N : ℝ)) * pY y) = (N : ℝ) / (pY y / P (k, y)) := by
          field_simp [hNpos.ne', hPpos.ne', hpYpos.ne']
        rw [harg, Real.logb_div hNpos.ne' (div_pos hpYpos hPpos).ne']
        simp only [Real.logb]
        ring
    unfold mutualInfoBits
    calc ∑ k, ∑ y, P (k, y) * Real.logb 2 (P (k, y) / ((∑ y', P (k, y')) * (∑ k', P (k', y))))
        = ∑ k, ∑ y, (P (k, y) * Real.logb 2 (N : ℝ) -
            (P (k, y) * Real.log (pY y / P (k, y))) / Real.log 2) :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun y _ => hterm k y
      _ = (∑ k, ∑ y, P (k, y) * Real.logb 2 (N : ℝ)) -
            ∑ k, ∑ y, (P (k, y) * Real.log (pY y / P (k, y))) / Real.log 2 := by
          simp_rw [Finset.sum_sub_distrib]
      _ = Real.logb 2 (N : ℝ) -
            (∑ k, ∑ y, P (k, y) * Real.log (pY y / P (k, y))) / Real.log 2 := by
          simp_rw [← Finset.sum_mul, hsumP, one_mul, ← Finset.sum_div]
  have hdiv : (∑ k : Fin N, ∑ y : Fin (N + 1), P (k, y) * Real.log (pY y / P (k, y))) / Real.log 2 ≤
      1 + p * Real.logb 2 (N : ℝ) := by
    calc (∑ k, ∑ y, P (k, y) * Real.log (pY y / P (k, y))) / Real.log 2
        ≤ (Real.log 2 + p * Real.log (N : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hcond_bound hlog2.le
      _ = 1 + p * Real.logb 2 (N : ℝ) := by
          rw [add_div, div_self hlog2.ne', mul_div_assoc, Real.logb]
  linarith

private lemma fano_code_le_blockCap {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i))
    (n N : ℕ) (hN : 1 ≤ N)
    (c : Fin N → Fin n → A) (X : Fin N → Matrix (Fin n → D) (Fin n → D) ℂ)
    (hX : IsSubPOVM X) :
    (1 - avgError (fun k => wordState S n (c k)) X) * Real.logb 2 (N : ℝ) - 1 ≤
      blockCap S n := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  -- Complete X to an (N+1)-outcome POVM Y
  let Y : Fin (N + 1) → Matrix (Fin n → D) (Fin n → D) ℂ :=
    Fin.snoc X (1 - ∑ k : Fin N, X k)
  have hY : IsPOVM Y := by
    refine ⟨fun y => ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_ y
      · simpa [Y] using hX.2
      · intro k; simpa [Y] using hX.1 k
    · rw [Fin.sum_univ_castSucc]
      simp [Y]
  -- Pushforward input distribution π on Fin n → A
  let π : (Fin n → A) → ℝ := fun u =>
    (1 / (N : ℝ)) * ((Finset.univ.filter fun k : Fin N => c k = u).card : ℝ)
  have hπ : π ∈ stdSimplex ℝ (Fin n → A) := by
    refine ⟨fun u => mul_nonneg (by positivity) (Nat.cast_nonneg _), ?_⟩
    simp only [π, ← Finset.mul_sum, ← Nat.cast_sum]
    have hcard : ∑ u : Fin n → A, (Finset.univ.filter fun k : Fin N => c k = u).card = N := by
      have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa using h.symm
    rw [hcard]
    field_simp [hNpos.ne']
  -- Channel transition probabilities q(u, y) = effectProb (Y y) (wordState S n u)
  let q : (Fin n → A) → Fin (N + 1) → ℝ := fun u y => effectProb (Y y) (wordState S n u)
  have hq0 : ∀ u y, 0 ≤ q u y := fun u y =>
    trace_mul_re_nonneg_of_posSemidef (hY.1 y) (posSemidef_wordState S (fun i => (hS i).1) n u)
  have hq1 : ∀ u, ∑ y : Fin (N + 1), q u y = 1 := fun u => by
    have htr : (wordState S n u).trace = 1 := trace_wordState S (fun i => (hS i).2) n u
    calc ∑ y : Fin (N + 1), effectProb (Y y) (wordState S n u)
        = ((∑ y : Fin (N + 1), Y y) * wordState S n u).trace.re := by
          simp only [effectProb, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ = (wordState S n u).trace.re := by rw [hY.2, one_mul]
      _ = 1 := by simp [htr]
  -- Apply fano_mutualInfoBits to (k, y) ↦ (1/N) * q (c k) y
  have hfano := fano_mutualInfoBits hN (fun k y => q (c k) y) (fun k y => hq0 (c k) y)
    (fun k => hq1 (c k))
  have havg_eq : (1 / (N : ℝ)) * ∑ k : Fin N, (1 - q (c k) (Fin.castSucc k)) =
      avgError (fun k => wordState S n (c k)) X := by
    simp [avgError, q, Y]
  rw [havg_eq] at hfano
  -- Show mutualInfoBits of (K, Y) equals shannonInfo (wordState S n) π Y
  have hMI_eq : mutualInfoBits (fun ky : Fin N × Fin (N + 1) => (1 / (N : ℝ)) * q (c ky.1) ky.2) =
      shannonInfo (wordState S n) π Y := by
    unfold shannonInfo mutualInfoBits
    have hmargY : ∀ y : Fin (N + 1),
        ∑ k : Fin N, (1 / (N : ℝ)) * q (c k) y = ∑ u : Fin n → A, π u * q u y := fun y => by
      rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin N => c k = u),
          (1 / (N : ℝ)) * q (c k) y =
          ∑ _k ∈ Finset.univ.filter (fun k : Fin N => c k = u), (1 / (N : ℝ)) * q u y :=
        Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      dsimp [π]
      ring
    have hmargK : ∀ k : Fin N, ∑ y : Fin (N + 1), (1 / (N : ℝ)) * q (c k) y = 1 / (N : ℝ) :=
      fun k => by rw [← Finset.mul_sum, hq1 (c k), mul_one]
    have hmargU : ∀ u : Fin n → A, ∑ y : Fin (N + 1), π u * q u y = π u :=
      fun u => by rw [← Finset.mul_sum, hq1 u, mul_one]
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ∑ k ∈ Finset.univ.filter (fun k : Fin N => c k = u),
        (1 / (N : ℝ)) * q (c k) y *
          Real.logb 2 ((1 / (N : ℝ)) * q (c k) y /
            ((∑ y', (1 / (N : ℝ)) * q (c k) y') * (∑ k', (1 / (N : ℝ)) * q (c k') y))) =
      π u * q u y *
        Real.logb 2 (π u * q u y /
          ((∑ y', π u * q u y') * (∑ u', π u' * q u' y)))
    simp_rw [hmargK, hmargU, hmargY]
    have hcongr : ∑ k ∈ Finset.univ.filter (fun k : Fin N => c k = u),
        (1 / (N : ℝ)) * q (c k) y *
          Real.logb 2 ((1 / (N : ℝ)) * q (c k) y / ((1 / (N : ℝ)) * ∑ u', π u' * q u' y)) =
        ∑ _k ∈ Finset.univ.filter (fun k : Fin N => c k = u),
          (1 / (N : ℝ)) * q u y *
            Real.logb 2 ((1 / (N : ℝ)) * q u y / ((1 / (N : ℝ)) * ∑ u', π u' * q u' y)) :=
      Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    by_cases hcard0 : (Finset.univ.filter (fun k : Fin N => c k = u)).card = 0
    · simp [π, hcard0]
    · have hπne : π u ≠ 0 := by
        dsimp [π]
        exact mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr hcard0)
      have hdiv_eq : (1 / (N : ℝ)) * q u y / ((1 / (N : ℝ)) * ∑ u', π u' * q u' y) =
          π u * q u y / (π u * ∑ u', π u' * q u' y) := by
        rw [mul_div_mul_left _ _ (by positivity : (1 / (N : ℝ)) ≠ 0),
          mul_div_mul_left _ _ hπne]
      rw [hdiv_eq]
      dsimp [π]
      ring
  have hle_cap : shannonInfo (wordState S n) π Y ≤ blockCap S n :=
    le_csSup (bddAbove_blockCap_set S hS n) ⟨π, hπ, N + 1, Y, hY, rfl⟩
  linarith

private lemma fano_minError_le_blockCap {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype D] [DecidableEq D] (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i))
    (n N : ℕ) (hN : 1 ≤ N) :
    (1 - minError S n N) * Real.logb 2 (N : ℝ) - 1 ≤ blockCap S n := by
  by_cases hN1 : N = 1
  · subst hN1
    simp only [Nat.cast_one, Real.logb_one, mul_zero, zero_sub]
    linarith [blockCap_nonneg S hS n]
  · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
      have : 2 ≤ N := by omega
      exact_mod_cast this
    have hlog_pos : 0 < Real.logb 2 (N : ℝ) :=
      Real.logb_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hN2)
    have hne : {e : ℝ | ∃ c : Fin N → Fin n → A,
        ∃ X : Fin N → Matrix (Fin n → D) (Fin n → D) ℂ,
        IsSubPOVM X ∧ e = avgError (fun k => wordState S n (c k)) X}.Nonempty := by
      refine ⟨avgError (fun _ : Fin N => wordState S n (fun _ => Classical.arbitrary A)) 0,
        fun _ _ => Classical.arbitrary A, 0, ?_, rfl⟩
      exact ⟨fun _ => Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
    have hlb : (Real.logb 2 (N : ℝ) - 1 - blockCap S n) / Real.logb 2 (N : ℝ) ≤ minError S n N := by
      apply le_csInf hne
      rintro e ⟨c, X, hX, rfl⟩
      have hcode := fano_code_le_blockCap S hS n N hN c X hX
      rw [div_le_iff₀ hlog_pos]
      linarith
    rw [div_le_iff₀ hlog_pos] at hlb
    linarith

theorem solution {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D]
    (S : A → Matrix D D ℂ) (hS : ∀ i, IsDensityMatrix (S i)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => minError S n ⌈(2 : ℝ) ^ ((n : ℝ) * (capacity S - δ))⌉₊) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n : ℕ => minError S n ⌊(2 : ℝ) ^ ((n : ℝ) * (capacity S + δ))⌋₊) atTop
        (𝓝 0) := by
  have hsup := (HolevoCQ.superadditive_limit S hS).2
  have hcap_bound := HolevoCQ.capacity_le_entropy_bound S hS
  constructor
  · -- Direct coding half: p(n, ⌈2^{n(C - δ)}⌉₊) → 0
    have hC_le : capacity S ≤ ⨆ π : stdSimplex ℝ A, holevoChi S π := by
      refine le_of_tendsto hsup ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)
      rw [div_le_iff₀ hn_pos]
      have h := hcap_bound n
      linarith
    have hne_simplex : Nonempty (stdSimplex ℝ A) := by
      let a₀ : A := Classical.arbitrary A
      refine ⟨⟨fun a => if a = a₀ then 1 else 0, ?_, ?_⟩⟩
      · intro a; dsimp; split_ifs <;> norm_num
      · simp
    have hlt : capacity S - δ / 4 < ⨆ π : stdSimplex ℝ A, holevoChi S π := by linarith
    obtain ⟨⟨π, hπ⟩, hπ_gt⟩ := exists_lt_of_lt_ciSup hlt
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨n₀, hn₀⟩ := HolevoCQ.eq_19 S hS π hπ (η / 8) (δ / 4) (by linarith) (by linarith)
    have hpow_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * (δ / 4)))) atTop (𝓝 0) := by
      have hrew : (fun n : ℕ => (2 : ℝ) ^ (-((n : ℝ) * (δ / 4)))) =
          fun n : ℕ => ((2 : ℝ) ^ (-(δ / 4))) ^ n := by
        ext n
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(δ / 4))) n, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hrew]
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [Metric.tendsto_atTop] at hpow_tendsto
    obtain ⟨n₁, hn₁⟩ := hpow_tendsto (η / 2) (by linarith)
    refine ⟨max n₀ n₁, fun n hn => ?_⟩
    have hn0 : n₀ ≤ n := le_of_max_le_left hn
    have hn1 : n₁ ≤ n := le_of_max_le_right hn
    set M : ℕ := ⌈(2 : ℝ) ^ ((n : ℝ) * (capacity S - δ))⌉₊
    have hM_pos : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have h19 := hn₀ n hn0 M hM_pos
    have hM_sub : ((M : ℝ) - 1) ≤ (2 : ℝ) ^ ((n : ℝ) * (capacity S - δ)) := by
      have hlt' : (M : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (capacity S - δ)) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    have hexp_le : (n : ℝ) * (capacity S - δ) + -((n : ℝ) * (holevoChi S π - 2 * (δ / 4))) ≤
        -((n : ℝ) * (δ / 4)) := by
      have hdiff : capacity S - δ - (holevoChi S π - 2 * (δ / 4)) ≤ -(δ / 4) := by
        change capacity S - δ / 4 < holevoChi S π at hπ_gt
        linarith
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    have hterm2 : ((M : ℝ) - 1) * (2 : ℝ) ^ (-((n : ℝ) * (holevoChi S π - 2 * (δ / 4)))) < η / 2 := by
      calc ((M : ℝ) - 1) * (2 : ℝ) ^ (-((n : ℝ) * (holevoChi S π - 2 * (δ / 4))))
          ≤ (2 : ℝ) ^ ((n : ℝ) * (capacity S - δ)) *
              (2 : ℝ) ^ (-((n : ℝ) * (holevoChi S π - 2 * (δ / 4)))) :=
            mul_le_mul_of_nonneg_right hM_sub (by positivity)
        _ = (2 : ℝ) ^ ((n : ℝ) * (capacity S - δ) + -((n : ℝ) * (holevoChi S π - 2 * (δ / 4)))) :=
            (Real.rpow_add (by norm_num) _ _).symm
        _ ≤ (2 : ℝ) ^ (-((n : ℝ) * (δ / 4))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ < η / 2 := by
            have hd := hn₁ n hn1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
            exact hd
    have hmin_nn : 0 ≤ minError S n M := minError_nonneg S hS n M
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hmin_nn]
    linarith
  · -- Converse half: p(n, ⌊2^{n(C + δ)}⌋₊) ↛ 0
    intro hT
    have hC_nn : 0 ≤ capacity S := by
      refine ge_of_tendsto hsup ?_
      filter_upwards with n
      exact div_nonneg (blockCap_nonneg S hS n) (Nat.cast_nonneg n)
    have hrate_pos : 0 < capacity S + δ := by linarith
    -- For sufficiently large n, 2^{n(C+δ)} ≥ 2 and minError ≤ 1/2
    have hpow_ge2 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)) := by
      have hnat : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (capacity S + δ) := by
        filter_upwards [Filter.eventually_ge_atTop (⌈(capacity S + δ)⁻¹⌉₊ + 1)] with n hn
        have h1 : (capacity S + δ)⁻¹ ≤ (n : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_of_succ_le hn)
        have := mul_le_mul_of_nonneg_right h1 hrate_pos.le
        rwa [inv_mul_cancel₀ hrate_pos.ne'] at this
      filter_upwards [hnat] with n hn
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
    have herr_le : ∀ᶠ n : ℕ in atTop,
        minError S n ⌊(2 : ℝ) ^ ((n : ℝ) * (capacity S + δ))⌋₊ ≤ 1 / 2 := by
      have hmem : Set.Iio (1 / 2 : ℝ) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by norm_num)
      filter_upwards [hT.eventually hmem] with n hn
      exact le_of_lt hn
    have hineq : ∀ᶠ n : ℕ in atTop,
        (1 - minError S n ⌊(2 : ℝ) ^ ((n : ℝ) * (capacity S + δ))⌋₊) *
          (capacity S + δ - 1 / (n : ℝ)) - 1 / (n : ℝ) ≤ blockCap S n / (n : ℝ) := by
      filter_upwards [hpow_ge2, herr_le, Filter.eventually_ge_atTop (1 : ℕ)] with n h2 herr hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn1)
      set M : ℕ := ⌊(2 : ℝ) ^ ((n : ℝ) * (capacity S + δ))⌋₊
      have hM_ge2 : 2 ≤ M := Nat.le_floor h2
      have hM_ge1 : 1 ≤ M := by omega
      have hM_lb : (2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)) / 2 ≤ (M : ℝ) := by
        have hlt := Nat.sub_one_lt_floor ((2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)))
        linarith
      have hlog_lb : (n : ℝ) * (capacity S + δ) - 1 ≤ Real.logb 2 (M : ℝ) := by
        have h1 : Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) * (capacity S + δ)) / 2) =
            (n : ℝ) * (capacity S + δ) - 1 := by
          rw [Real.logb_div (by positivity) (by norm_num),
            Real.logb_rpow (by norm_num) (by norm_num),
            Real.logb_self_eq_one (by norm_num)]
        rw [← h1]
        exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hM_lb
      have hfano := fano_minError_le_blockCap S hS n M hM_ge1
      have h1m_nn : 0 ≤ 1 - minError S n M := by linarith
      have hcomb : (1 - minError S n M) * ((n : ℝ) * (capacity S + δ) - 1) - 1 ≤ blockCap S n :=
        le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left hlog_lb h1m_nn) 1) hfano
      have hdiv := div_le_div_of_nonneg_right hcomb hn_pos.le
      have hlhs : ((1 - minError S n M) * ((n : ℝ) * (capacity S + δ) - 1) - 1) / (n : ℝ) =
          (1 - minError S n M) * (capacity S + δ - 1 / (n : ℝ)) - 1 / (n : ℝ) := by
        field_simp [hn_pos.ne']
      linarith
    have hinv_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [one_div, Function.comp_def] using
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlhs_tendsto : Tendsto (fun n : ℕ =>
        (1 - minError S n ⌊(2 : ℝ) ^ ((n : ℝ) * (capacity S + δ))⌋₊) *
          (capacity S + δ - 1 / (n : ℝ)) - 1 / (n : ℝ))
        atTop (𝓝 (capacity S + δ)) := by
      have h1 : Tendsto (fun n : ℕ => 1 - minError S n ⌊(2 : ℝ) ^ ((n : ℝ) * (capacity S + δ))⌋₊)
          atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub hT
      have h2 : Tendsto (fun n : ℕ => capacity S + δ - 1 / (n : ℝ))
          atTop (𝓝 (capacity S + δ - 0)) := tendsto_const_nhds.sub hinv_tendsto
      have h3 := (h1.mul h2).sub hinv_tendsto
      simpa using h3
    have hcontra : capacity S + δ ≤ capacity S :=
      le_of_tendsto_of_tendsto hlhs_tendsto hsup hineq
    linarith
