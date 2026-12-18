-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.Supplement.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:52:16.493513+00:00
-- url     : https://prove2.me/submissions/2c977f35-a876-427f-bd19-fea03659ff96

import Mathlib
import Definitions.hex_f9.hex_35.Def_FuchsVdGraaf_IsPOVM
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Definitions.hex_f3.hex_38.Def_QuantumCycleColoring_FourColor_CycleAlgorithm
import Definitions.hex_34.hex_16.Def_QuantumCycleColoring_FourColor_Supplement_AlgorithmFamily
import Theorems.hex_a2.hex_46.Thm_QuantumCycleColoring_FourColor_collision_eq_energy
import Theorems.hex_7b.hex_d0.Thm_QuantumCycleColoring_FourColor_normal_form_eq_26

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor.Supplement
open QuantumCycleColoring.FourColor Matrix

namespace QuantumCycleColoring.FourColor.Supplement.T61

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The Born-rule probabilities of a normal-form algorithm are nonnegative. -/
lemma out_nonneg {q : ℕ} (n : ℕ) [NeZero n] (Λ : Matrix d d ℂ)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) (c : ZMod n → Fin q) :
    0 ≤ outputProb n (vecConjState Λ) P c := by
  have hdec : ∀ k, ∃ (m : ℕ) (v : Fin m → (d × d → ℂ)),
      P k = ∑ r, vecMulVec (v r) (star (v r)) :=
    fun k => Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (hP.1 k)
  choose m v hv using hdec
  set Ψ : d × d → ℂ := vecM (conjM Λ) with hΨ
  -- expand the product of POVM entries
  have hprod : ∀ x y : ZMod n → d × d,
      (∏ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1)) =
        ∑ ρ : (j : ZMod n) → Fin (m (c j)),
          (∏ j : ZMod n, v (c j) (ρ j) ((x (j - 1)).2, (x j).1)) *
            star (∏ j : ZMod n, v (c j) (ρ j) ((y (j - 1)).2, (y j).1)) := by
    intro x y
    have h1 : ∀ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1) =
        ∑ r : Fin (m (c j)), v (c j) r ((x (j - 1)).2, (x j).1) *
          star (v (c j) r ((y (j - 1)).2, (y j).1)) := by
      intro j
      rw [hv (c j)]
      simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    simp only [h1]
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, star_prod, ← Finset.prod_mul_distrib]
  have hstate : ∀ x y : ZMod n → d × d, (∏ j : ZMod n, vecConjState Λ (y j) (x j)) =
      (∏ j, Ψ (y j)) * star (∏ j, Ψ (x j)) := by
    intro x y
    simp only [vecConjState, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_prod,
      Finset.prod_mul_distrib, hΨ]
  set A : ((j : ZMod n) → Fin (m (c j))) → (ZMod n → d × d) → ℂ :=
    fun ρ x => ∏ j : ZMod n, v (c j) (ρ j) ((x (j - 1)).2, (x j).1) with hA
  set Φ : (ZMod n → d × d) → ℂ := fun x => ∏ j, Ψ (x j) with hΦ
  have key : (∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
      (∑ ρ : (j : ZMod n) → Fin (m (c j)), A ρ x * star (A ρ y)) * (Φ y * star (Φ x))) =
      ∑ ρ : (j : ZMod n) → Fin (m (c j)),
        (∑ x : ZMod n → d × d, A ρ x * star (Φ x)) *
          star (∑ y : ZMod n → d × d, A ρ y * star (Φ y)) := by
    calc (∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
          (∑ ρ : (j : ZMod n) → Fin (m (c j)), A ρ x * star (A ρ y)) * (Φ y * star (Φ x)))
        = ∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d, ∑ ρ : (j : ZMod n) → Fin (m (c j)),
            A ρ x * star (A ρ y) * (Φ y * star (Φ x)) := by simp only [Finset.sum_mul]
      _ = ∑ x : ZMod n → d × d, ∑ ρ : (j : ZMod n) → Fin (m (c j)), ∑ y : ZMod n → d × d,
            A ρ x * star (A ρ y) * (Φ y * star (Φ x)) :=
          Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
      _ = ∑ ρ : (j : ZMod n) → Fin (m (c j)), ∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
            A ρ x * star (A ρ y) * (Φ y * star (Φ x)) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl (fun ρ _ => ?_)
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          simp only [star_mul', star_star]
          ring
  unfold outputProb
  simp only [hprod, hstate]
  rw [key, Complex.re_sum]
  refine Finset.sum_nonneg fun ρ _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [← Complex.ofReal_pow, Complex.ofReal_re]
  positivity


lemma norm_one (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1) :
    ∑ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β) = 1 := by
  have h : ∑ i, ∑ j, ‖Λ i j‖ ^ 2 = 1 := by
    have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity
    have := hΛF
    rw [frobNorm, Real.sqrt_eq_one] at this
    exact this
  have h2 : ∀ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β) =
      ((‖Λ β.1 β.2‖ ^ 2 : ℝ) : ℂ) := by
    intro β
    simp only [vecM, conjM, Matrix.map_apply, star_star]
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [h2, Fintype.sum_prod_type]
  rw [← Complex.ofReal_one, ← h]
  push_cast
  rfl

/-- The Born-rule probabilities of a normal-form algorithm sum to one. -/
lemma out_sum {q : ℕ} (n : ℕ) [NeZero n] (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1)
    (P : Fin q → Matrix (d × d) (d × d) ℂ) (hP : FuchsVdGraaf.IsPOVM P) :
    ∑ c : ZMod n → Fin q, outputProb n (vecConjState Λ) P c = 1 := by
  set Ψ : d × d → ℂ := vecM (conjM Λ) with hΨ
  unfold outputProb
  rw [← Complex.re_sum]
  have h1 : ∀ x y : ZMod n → d × d,
      ∑ c : ZMod n → Fin q, ∏ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1) =
        if x = y then 1 else 0 := by
    intro x y
    rw [← Fintype.prod_sum (fun j k => P k ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1))]
    have h2 : ∀ j : ZMod n, ∑ k, P k ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1) =
        if ((x (j - 1)).2, (x j).1) = ((y (j - 1)).2, (y j).1) then 1 else 0 := by
      intro j
      rw [← Matrix.sum_apply, hP.2, Matrix.one_apply]
    simp only [h2]
    rw [Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h
      funext i
      have ha := Prod.mk.inj (h i (Finset.mem_univ _))
      have hb := Prod.mk.inj (h (i + 1) (Finset.mem_univ _))
      rw [show i + 1 - 1 = i by ring] at hb
      exact Prod.ext ha.2 hb.1
    · intro h j _
      rw [h]
  have h3 : ∑ c : ZMod n → Fin q, ∑ x : ZMod n → d × d, ∑ y : ZMod n → d × d,
      (∏ j : ZMod n, P (c j) ((x (j - 1)).2, (x j).1) ((y (j - 1)).2, (y j).1)) *
        ∏ j : ZMod n, vecConjState Λ (y j) (x j) =
      ∑ x : ZMod n → d × d, ∏ j : ZMod n, (Ψ (x j) * star (Ψ (x j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, h1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [vecConjState, ketBra, Matrix.vecMulVec_apply, hΨ]
  rw [h3, ← Fintype.prod_sum (fun _ β => Ψ β * star (Ψ β)), hΨ]
  rw [show (∏ _j : ZMod n, ∑ β : d × d, vecM (conjM Λ) β * star (vecM (conjM Λ) β)) = 1 by
    simp only [norm_one Λ hΛF, Finset.prod_const_one]]
  simp


/-- The collision probability on an edge is the total energy. -/
lemma collision_sum {q : ℕ} (hq : 2 ≤ q) (n : ℕ) [NeZero n] (hn : 3 ≤ n) (Λ : Matrix d d ℂ)
    (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) (P : Fin q → Matrix (d × d) (d × d) ℂ)
    (hP : FuchsVdGraaf.IsPOVM P) (ℓ : ZMod n) :
    ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => c ℓ = c (ℓ + 1)),
      outputProb n (vecConjState Λ) P c = ∑ i, energy Λ (P i) := by
  rw [← Finset.sum_fiberwise _ (fun c : ZMod n → Fin q => c ℓ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← QuantumCycleColoring.FourColor.collision_eq_energy q hq Λ hΛ hΛF P hP n hn ℓ i,
    Finset.filter_filter]
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, h2 ▸ h1.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.trans h2.symm, h1⟩

lemma proper_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) [NeZero n] (hn : 3 ≤ n) (Λ : Matrix d d ℂ)
    (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) (P : Fin q → Matrix (d × d) (d × d) ℂ)
    (hP : FuchsVdGraaf.IsPOVM P) :
    properColoringProb n (vecConjState Λ) P ≤ 1 - ∑ i, energy Λ (P i) := by
  unfold properColoringProb
  rw [← collision_sum hq n hn Λ hΛ hΛF P hP 0, ← out_sum n Λ hΛF P hP,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : ZMod n → Fin q => c 0 = c (0 + 1)),
    add_sub_cancel_left]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc 0
  · intro c _ _
    exact out_nonneg n Λ P hP c

lemma proper_ge {q : ℕ} (hq : 2 ≤ q) (n : ℕ) [NeZero n] (hn : 3 ≤ n) (Λ : Matrix d d ℂ)
    (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1) (P : Fin q → Matrix (d × d) (d × d) ℂ)
    (hP : FuchsVdGraaf.IsPOVM P) :
    1 - (n : ℝ) * ∑ i, energy Λ (P i) ≤ properColoringProb n (vecConjState Λ) P := by
  unfold properColoringProb
  set p := outputProb n (vecConjState Λ) P with hp
  have htot := out_sum n Λ hΛF P hP
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun c : ZMod n → Fin q => ∀ ℓ : ZMod n, c ℓ ≠ c (ℓ + 1))] at htot
  have hbad : ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => ¬ ∀ ℓ : ZMod n, c ℓ ≠ c (ℓ + 1)),
      p c ≤ (n : ℝ) * ∑ i, energy Λ (P i) := by
    calc ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => ¬ ∀ ℓ : ZMod n, c ℓ ≠ c (ℓ + 1)), p c
        ≤ ∑ c : ZMod n → Fin q, ∑ ℓ : ZMod n, (if c ℓ = c (ℓ + 1) then p c else 0) := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun c _ => ?_
          have hnn : ∀ ℓ : ZMod n, 0 ≤ (if c ℓ = c (ℓ + 1) then p c else 0) :=
            fun ℓ => ite_nonneg (out_nonneg n Λ P hP c) le_rfl
          by_cases h : ∀ ℓ : ZMod n, c ℓ ≠ c (ℓ + 1)
          · rw [if_neg (not_not.mpr h)]
            exact Finset.sum_nonneg fun ℓ _ => hnn ℓ
          · rw [if_pos h]
            push_neg at h
            obtain ⟨ℓ0, hℓ0⟩ := h
            calc p c = if c ℓ0 = c (ℓ0 + 1) then p c else 0 := by rw [if_pos hℓ0]
              _ ≤ ∑ ℓ : ZMod n, (if c ℓ = c (ℓ + 1) then p c else 0) :=
                  Finset.single_le_sum (f := fun ℓ => if c ℓ = c (ℓ + 1) then p c else 0)
                    (fun ℓ _ => hnn ℓ) (Finset.mem_univ ℓ0)
      _ = ∑ ℓ : ZMod n, ∑ c ∈ Finset.univ.filter (fun c : ZMod n → Fin q => c ℓ = c (ℓ + 1)),
            p c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_filter]
      _ = (n : ℝ) * ∑ i, energy Λ (P i) := by
          simp only [hp, collision_sum hq n hn Λ hΛ hΛF P hP, Finset.sum_const, Finset.card_univ,
            ZMod.card, nsmul_eq_mul]
  linarith


lemma density_vec (Λ : Matrix d d ℂ) (hΛF : frobNorm Λ = 1) : IsDensityMatrix (vecConjState Λ) := by
  constructor
  · rw [Matrix.posSemidef_iff_eq_sum_vecMulVec]
    exact ⟨1, fun _ => vecM (conjM Λ), by simp [vecConjState, ketBra]⟩
  · rw [← norm_one Λ hΛF]
    simp [vecConjState, ketBra, Matrix.trace, Matrix.vecMulVec_apply]

end QuantumCycleColoring.FourColor.Supplement.T61

open QuantumCycleColoring.FourColor.Supplement.T61

/-- Theorem 6.1, pp.40–41 (Gur–Li, STOC 2027 #515). -/
theorem solution (q : ℕ) (hq : 2 ≤ q) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (d : Type) [Fintype d] [DecidableEq d] (Λ : Matrix d d ℂ), Λ.PosSemidef →
        frobNorm Λ = 1 →
        ∀ (P : Fin q → Matrix (d × d) (d × d) ℂ), FuchsVdGraaf.IsPOVM P →
        C ≤ ∑ i, energy Λ (P i)) ↔
    (∀ F : AlgorithmFamily q, ¬ F.SolvesWHP) := by
  constructor
  · rintro ⟨C, hC, hbound⟩ F ⟨A, k, hA, hk, m₀, hm⟩
    have hsucc : ∀ m, F.successProb m ≤ 1 - C := by
      intro m
      obtain ⟨N, Λ, P', hΛ, hΛF, hP', hlaw⟩ := QuantumCycleColoring.FourColor.normal_form_eq_26 q hq
        (F.a (m + 3)) (F.b (m + 3)) (F.ρ (m + 3)) (F.isDensity (m + 3)) (F.P (m + 3))
        (F.isPOVM (m + 3))
      have h1 : F.successProb m = properColoringProb (m + 3) (vecConjState Λ) P' := by
        unfold AlgorithmFamily.successProb properColoringProb
        exact Finset.sum_congr rfl fun c _ => hlaw (m + 3) (by omega) c
      rw [h1]
      have h2 := proper_le hq (m + 3) (by omega) Λ hΛ hΛF P' hP'
      have h3 := hbound (Fin N) Λ hΛ hΛF P' hP'
      linarith
    -- a large cycle length contradicts the high-probability bound
    set T : ℝ := (A / C) ^ (1 / k) with hT
    have hT0 : 0 ≤ T := Real.rpow_nonneg (div_nonneg hA.le hC.le) _
    set m := max m₀ ⌈T⌉₊ with hmdef
    have hmT : T < ((m + 3 : ℕ) : ℝ) := by
      have h1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
      have h2 : (⌈T⌉₊ : ℝ) ≤ m := by exact_mod_cast le_max_right m₀ ⌈T⌉₊
      push_cast
      linarith
    have hpow : A / C < ((m + 3 : ℕ) : ℝ) ^ k := by
      have h1 : T ^ k = A / C := by
        rw [hT, ← Real.rpow_mul (div_nonneg hA.le hC.le), one_div, inv_mul_cancel₀ hk.ne',
          Real.rpow_one]
      rw [← h1]
      exact Real.rpow_lt_rpow hT0 hmT hk
    have hpos : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) ^ k := by positivity
    have h1 := hm m (le_max_left m₀ ⌈T⌉₊)
    have h2 := hsucc m
    have h3 : C ≤ A / ((m + 3 : ℕ) : ℝ) ^ k := by linarith
    rw [le_div_iff₀ hpos] at h3
    rw [div_lt_iff₀ hC] at hpow
    linarith
  · intro hF
    by_contra hcon
    push_neg at hcon
    have hw : ∀ n : ℕ, ∃ (d : Type) (_ : Fintype d) (_ : DecidableEq d) (Λ : Matrix d d ℂ)
        (P : Fin q → Matrix (d × d) (d × d) ℂ), Λ.PosSemidef ∧ frobNorm Λ = 1 ∧
          FuchsVdGraaf.IsPOVM P ∧ ∑ i, energy Λ (P i) < 1 / ((n : ℝ) + 1) ^ 2 := by
      intro n
      obtain ⟨d, i1, i2, Λ, hΛ, hΛF, P, hP, hE⟩ := hcon (1 / ((n : ℝ) + 1) ^ 2) (by positivity)
      exact ⟨d, i1, i2, Λ, P, hΛ, hΛF, hP, hE⟩
    choose dd fi de Λs Ps hΛs hFs hPs hEs using hw
    let F : AlgorithmFamily q :=
      { a := dd, b := dd, fa := fi, da := de, fb := fi, db := de,
        ρ := fun n => vecConjState (Λs n), P := Ps,
        isDensity := fun n => density_vec (Λs n) (hFs n), isPOVM := hPs }
    apply hF F
    refine ⟨1, 1, one_pos, one_pos, 0, fun m _ => ?_⟩
    have h1 := proper_ge hq (m + 3) (by omega) (Λs (m + 3)) (hΛs (m + 3)) (hFs (m + 3))
      (Ps (m + 3)) (hPs (m + 3))
    have h2 := hEs (m + 3)
    show 1 - 1 / ((m + 3 : ℕ) : ℝ) ^ (1 : ℝ) ≤
      properColoringProb (m + 3) (vecConjState (Λs (m + 3))) (Ps (m + 3))
    rw [Real.rpow_one]
    have hn : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
    have h3 : ((m + 3 : ℕ) : ℝ) * ∑ i, energy (Λs (m + 3)) (Ps (m + 3) i) ≤
        1 / ((m + 3 : ℕ) : ℝ) := by
      have h4 : 1 / (((m + 3 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((m + 3 : ℕ) : ℝ) ^ 2 := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have h5 : ∑ i, energy (Λs (m + 3)) (Ps (m + 3) i) ≤ 1 / ((m + 3 : ℕ) : ℝ) ^ 2 := by
        linarith
      calc ((m + 3 : ℕ) : ℝ) * ∑ i, energy (Λs (m + 3)) (Ps (m + 3) i)
          ≤ ((m + 3 : ℕ) : ℝ) * (1 / ((m + 3 : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h5 hn.le
        _ = 1 / ((m + 3 : ℕ) : ℝ) := by field_simp
    linarith
