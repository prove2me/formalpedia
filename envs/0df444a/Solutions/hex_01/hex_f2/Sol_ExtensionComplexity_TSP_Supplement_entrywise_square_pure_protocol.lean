-- Prove2me | solution 1 for ExtensionComplexity.TSP.Supplement.entrywise_square_pure_protocol
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:19:25.525736+00:00
-- url     : https://prove2.me/submissions/0340f8e0-5dcf-473c-b8f2-bfb011bdf139

import Mathlib
import Definitions.hex_20.hex_e3.Def_ExtensionComplexity_TSP_Supplement_OneWayProtocol

open ExtensionComplexity
open ExtensionComplexity.TSP
open ExtensionComplexity.TSP.Supplement

/-- Theorem 16, p. 17:18: the square is entrywise and every message is pure.
The zero-rank and empty-matrix cases are included. -/
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M N : Matrix ι κ ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (r : ℕ) (hRank : Matrix.rank N = r) (hSquare : ∀ i j, M i j = (N i j) ^ 2) :
    ∃ P : OneWayProtocol ι κ (r + 1), P.Computes M ∧ P.PureMessages := by
      classical
      obtain ⟨a, b, hab⟩ : ∃ (a : ι → Fin r → ℝ) (b : κ → Fin r → ℝ),
          ∀ i j, N i j = ∑ k, a i k * b j k := by
        have hV : Module.finrank ℝ (LinearMap.range N.mulVecLin) = r := hRank
        let e := Module.finBasisOfFinrankEq ℝ (LinearMap.range N.mulVecLin) hV
        have hmem : ∀ j, (fun i => N i j) ∈ LinearMap.range N.mulVecLin := fun j =>
          ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
        refine ⟨fun i k => (e k : ι → ℝ) i, fun j k => e.repr ⟨_, hmem j⟩ k, fun i j => ?_⟩
        have h := congrArg (fun v : LinearMap.range N.mulVecLin => (v : ι → ℝ) i)
          (e.sum_repr ⟨_, hmem j⟩)
        simp only at h
        rw [← h, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        simp [mul_comm]
      set α2 : ℝ := 1 + ∑ i, ∑ k, a i k ^ 2 with hα2
      set β : ℝ := 1 + ∑ j, ∑ k, b j k ^ 2 with hβ
      have hα2pos : 0 < α2 := by positivity
      have hβpos : 0 < β := by positivity
      have ha_le : ∀ i, ∑ k, a i k ^ 2 ≤ α2 := fun i => by
        have : ∑ k, a i k ^ 2 ≤ ∑ i, ∑ k, a i k ^ 2 :=
          Finset.single_le_sum (f := fun i => ∑ k, a i k ^ 2) (fun i _ => by positivity)
            (Finset.mem_univ i)
        linarith
      have hb_le : ∀ j, ∑ k, b j k ^ 2 ≤ β := fun j => by
        have : ∑ k, b j k ^ 2 ≤ ∑ j, ∑ k, b j k ^ 2 :=
          Finset.single_le_sum (f := fun j => ∑ k, b j k ^ 2) (fun j _ => by positivity)
            (Finset.mem_univ j)
        linarith
      let φ : ι → Fin (r + 1) → ℝ := fun i =>
        Fin.snoc (fun k => a i k / Real.sqrt α2) (Real.sqrt (1 - (∑ k, a i k ^ 2) / α2))
      let u : κ → Fin (r + 1) → ℝ := fun j => Fin.snoc (fun k => b j k / Real.sqrt β) 0
      have hφnorm : ∀ i, ∑ k, φ i k ^ 2 = 1 := by
        intro i
        rw [Fin.sum_univ_castSucc]
        simp only [φ, Fin.snoc_castSucc, Fin.snoc_last]
        rw [Real.sq_sqrt (by rw [sub_nonneg, div_le_one hα2pos]; exact ha_le i)]
        simp only [div_pow, Real.sq_sqrt hα2pos.le, ← Finset.sum_div]
        ring
      have hunorm : ∀ j, ∑ k, u j k ^ 2 ≤ 1 := by
        intro j
        rw [Fin.sum_univ_castSucc]
        simp only [u, Fin.snoc_castSucc, Fin.snoc_last, div_pow, Real.sq_sqrt hβpos.le,
          ← Finset.sum_div]
        have := hb_le j
        rw [← div_le_one hβpos] at this
        nlinarith
      have hdot : ∀ i j, (∑ k, u j k * φ i k) ^ 2 * (α2 * β) = N i j ^ 2 := by
        intro i j
        rw [Fin.sum_univ_castSucc]
        simp only [u, φ, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
        rw [hab]
        have : ∑ k, b j k / √β * (a i k / √α2) = (∑ k, a i k * b j k) / (√α2 * √β) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          field_simp
        rw [this, div_pow, mul_pow, Real.sq_sqrt hα2pos.le, Real.sq_sqrt hβpos.le]
        field_simp
      let ρ : ι → QuantumState (r + 1) := fun i =>
        { density := Matrix.vecMulVec (φ i) (φ i)
          positive := by simpa using Matrix.posSemidef_vecMulVec_self_star (φ i)
          trace_one := by
            rw [Matrix.trace_vecMulVec]
            simp only [dotProduct, ← sq]
            exact hφnorm i }
      have hE1 : ∀ j, (Matrix.vecMulVec (u j) (u j)).PosSemidef := fun j => by
        simpa using Matrix.posSemidef_vecMulVec_self_star (u j)
      have hE0 : ∀ j, (1 - Matrix.vecMulVec (u j) (u j)).PosSemidef := fun j => by
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
        · exact Matrix.isHermitian_one.sub (hE1 j).isHermitian
        · intro x
          simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
            Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u j) x
          have hx : 0 ≤ ∑ k, x k ^ 2 := by positivity
          have h1 := hunorm j
          simp only [dotProduct]
          rw [show ∑ k, x k * x k = ∑ k, x k ^ 2 by simp [sq]]
          rw [show ∑ k, x k * u j k = ∑ k, u j k * x k by simp [mul_comm]]
          nlinarith
      let E : κ → LabelledPOVM (r + 1) := fun j =>
        { outcomeCount := 2
          label := ![α2 * β, 0]
          effect := ![Matrix.vecMulVec (u j) (u j), 1 - Matrix.vecMulVec (u j) (u j)]
          positive := by
            intro o
            fin_cases o
            · exact hE1 j
            · exact hE0 j
          complete := by simp [Fin.sum_univ_two] }
      refine ⟨⟨ρ, E, ?_⟩, ?_, ?_⟩
      · intro j o
        fin_cases o <;> simp [E] <;> positivity
      · intro i j
        show ∑ o, (E j).label o * (E j).probability (ρ i) o = M i j
        rw [Fin.sum_univ_two]
        simp only [E, ρ, LabelledPOVM.probability, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, zero_mul, add_zero, Matrix.vecMulVec_mul_vecMulVec,
          Matrix.trace_vecMulVec, dotProduct_smul, smul_eq_mul]
        rw [hSquare, ← hdot i j]
        simp only [dotProduct]
        ring
      · intro i
        exact ⟨φ i, hφnorm i, rfl⟩
