-- Prove2me | solution 1 for IQCAlg.Main.p_weighted_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:21.128583+00:00
-- url     : https://prove2.me/submissions/ca4d5c8b-14d0-425b-bad6-cb1827fc83c8

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_94.hex_43.Def_IQCAlg_Main_Setting
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.Ring

open Matrix IQCAlg.Main

private lemma mixed_qf {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (B : Matrix μ ι ℝ) (P : Matrix μ μ ℝ) (C : Matrix μ κ ℝ)
    (x : ι → ℝ) (y : κ → ℝ) :
    x ⬝ᵥ ((Bᵀ * P * C) *ᵥ y) =
      (B *ᵥ x) ⬝ᵥ (P *ᵥ (C *ᵥ y)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma block_qf {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix μ ι ℝ) (D : Matrix μ κ ℝ)
    (P : Matrix ι ι ℝ) (M : Matrix μ μ ℝ) (lam rho : ℝ)
    (x : ι → ℝ) (u : κ → ℝ) :
    (Sum.elim x u) ⬝ᵥ
      ((fromBlocks (Aᵀ * P * A - rho ^ 2 • P) (Aᵀ * P * B)
          (Bᵀ * P * A) (Bᵀ * P * B) +
          lam • ((fromCols C D)ᵀ * M * fromCols C D)) *ᵥ Sum.elim x u) =
      (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) -
        rho ^ 2 * (x ⬝ᵥ (P *ᵥ x)) +
        lam * ((C *ᵥ x + D *ᵥ u) ⬝ᵥ (M *ᵥ (C *ᵥ x + D *ᵥ u))) := by
  simp only [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul,
    smul_eq_mul, mixed_qf, fromCols_mulVec_sumElim, fromBlocks_mulVec,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr, sumElim_dotProduct_sumElim,
    sub_mulVec, dotProduct_sub, mulVec_add, add_dotProduct]
  ring

private lemma block_dissipation {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (C : Matrix μ ι ℝ) (D : Matrix μ κ ℝ)
    (P : Matrix ι ι ℝ) (M : Matrix μ μ ℝ) (lam rho : ℝ)
    (h : (-(fromBlocks (Aᵀ * P * A - rho ^ 2 • P) (Aᵀ * P * B)
      (Bᵀ * P * A) (Bᵀ * P * B) + lam • ((fromCols C D)ᵀ * M * fromCols C D))).PosSemidef)
    (x : ι → ℝ) (u : κ → ℝ) :
    (A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u)) -
      rho ^ 2 * (x ⬝ᵥ (P *ᵥ x)) +
      lam * ((C *ᵥ x + D *ᵥ u) ⬝ᵥ (M *ᵥ (C *ᵥ x + D *ᵥ u))) ≤ 0 := by
  have hh := h.dotProduct_mulVec_nonneg (Sum.elim x u)
  simp only [star_trivial, neg_mulVec, dotProduct_neg, neg_nonneg] at hh
  rw [block_qf] at hh
  exact hh

/-- (3.10), proof of Theorem 4, p. 11. If `(P, λ)` satisfies the LMI (3.9) and
`(x⋆, u⋆, z⋆)` is a fixed point of (3.7) (`x⋆ = Âx⋆ + B̂u⋆`, `z⋆ = Ĉx⋆ + D̂u⋆`), then for every
state `x` and input `u`, with `x⁺ = Âx + B̂u` and `z = Ĉx + D̂u`,
`(x⁺ − x⋆)ᵀP(x⁺ − x⋆) − ρ²(x − x⋆)ᵀP(x − x⋆) + λ(z − z⋆)ᵀM(z − z⋆) ≤ 0`. -/
private theorem iqc_step {nξ d nζ nz : ℕ}
    (A : Matrix (Fin nξ) (Fin nξ) ℝ) (B : Matrix (Fin nξ) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin nξ) ℝ) (Ψ : IQCFilter d nζ nz)
    (M : Matrix (Fin nz) (Fin nz) ℝ)
    (P : Matrix (Fin nξ ⊕ Fin nζ) (Fin nξ ⊕ Fin nζ) ℝ) (lam ρ : ℝ)
    (hLMI : (-(lmiMat A B C Ψ M P lam ρ)).PosSemidef)
    (xs : Fin nξ ⊕ Fin nζ → ℝ) (us : Fin d → ℝ) (zs : Fin nz → ℝ)
    (hxs : xs = Ahat A C Ψ *ᵥ xs + Bhat B Ψ *ᵥ us)
    (hzs : zs = Chat C Ψ *ᵥ xs + Dhat Ψ *ᵥ us)
    (x : Fin nξ ⊕ Fin nζ → ℝ) (u : Fin d → ℝ) :
    qf P (Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u - xs) - ρ ^ 2 * qf P (x - xs) +
        lam * qf M (Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u - zs) ≤ 0 := by
  have hstep := block_dissipation
    (Ahat A C Ψ) (Bhat B Ψ) (Chat C Ψ) (Dhat Ψ)
    P M lam ρ
    (by simpa only [lmiMat] using hLMI)
    (x - xs) (u - us)
  have hstate :
      Ahat A C Ψ *ᵥ (x - xs) + Bhat B Ψ *ᵥ (u - us) =
        Ahat A C Ψ *ᵥ x + Bhat B Ψ *ᵥ u - xs := by
    rw [mulVec_sub, mulVec_sub, sub_add_sub_comm, ← hxs]
  have houtput :
      Chat C Ψ *ᵥ (x - xs) + Dhat Ψ *ᵥ (u - us) =
        Chat C Ψ *ᵥ x + Dhat Ψ *ᵥ u - zs := by
    rw [mulVec_sub, mulVec_sub, sub_add_sub_comm, ← hzs]
  simpa only [hstate, houtput, qf] using hstep


open scoped BigOperators

private theorem weighted_telescope (a : ℝ) (ha : 0 < a)
    (V Q : ℕ → ℝ) (lam : ℝ)
    (hstep : ∀ k : ℕ, V (k + 1) - a * V k + lam * Q k ≤ 0) :
    ∀ k : ℕ, a * (a ^ k)⁻¹ * V k - a * V 0 +
      lam * ∑ t ∈ Finset.range k, (a ^ t)⁻¹ * Q t ≤ 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hw : 0 ≤ (a ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg ha.le k)
    have hs := mul_nonpos_of_nonneg_of_nonpos hw (hstep k)
    have hfac : a * (a ^ (k + 1))⁻¹ = (a ^ k)⁻¹ := by
      rw [pow_succ, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    calc
      _ =
          (a * (a ^ k)⁻¹ * V k - a * V 0 +
            lam * ∑ t ∈ Finset.range k, (a ^ t)⁻¹ * Q t) +
          (a ^ k)⁻¹ * (V (k + 1) - a * V k + lam * Q k) := by
        rw [Finset.sum_range_succ, hfac]
        ring
      _ ≤ 0 := add_nonpos ih hs


private theorem state_eq {nξ d nζ nz : ℕ}
    (A : Matrix (Fin nξ) (Fin nξ) ℝ) (B : Matrix (Fin nξ) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin nξ) ℝ) (Ψ : IQCFilter d nζ nz) (ζs : Fin nζ → ℝ)
    (ξ : ℕ → Fin nξ → ℝ) (u : ℕ → Fin d → ℝ)
    (hξ : ∀ k, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ u k) :
    ∀ k,
      Sum.elim (ξ (k + 1)) (psiState Ψ ζs (fun j => C *ᵥ ξ j) u (k + 1)) =
          Ahat A C Ψ *ᵥ Sum.elim (ξ k) (psiState Ψ ζs (fun j => C *ᵥ ξ j) u k) +
            Bhat B Ψ *ᵥ u k ∧
        psiOut Ψ ζs (fun j => C *ᵥ ξ j) u k =
          Chat C Ψ *ᵥ Sum.elim (ξ k) (psiState Ψ ζs (fun j => C *ᵥ ξ j) u k) +
            Dhat Ψ *ᵥ u k := by
  intro k
  constructor
  · funext i
    cases i with
    | inl i =>
        simp [Ahat, Bhat, fromBlocks_mulVec, hξ k]
    | inr i =>
        simp [Ahat, Bhat, fromBlocks_mulVec, psiState,
          mulVec_mulVec, add_comm, add_left_comm]
  · simp [psiOut, Chat, Dhat, mulVec_mulVec, add_comm, add_left_comm]


private theorem weighted_decay (a : ℝ) (ha : 0 < a)
    (V Q : ℕ → ℝ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hstep : ∀ k : ℕ, V (k + 1) - a * V k + lam * Q k ≤ 0)
    (hsum : ∀ k : ℕ, 0 ≤ ∑ t ∈ Finset.range k, (a ^ t)⁻¹ * Q t) :
    ∀ k : ℕ, V k ≤ a ^ k * V 0 := by
  intro k
  have hk := weighted_telescope a ha V Q lam hstep k
  have hpos := mul_nonneg hlam (hsum k)
  have hv : a * (a ^ k)⁻¹ * V k ≤ a * V 0 := by linarith
  have hp : a ^ k ≠ 0 := pow_ne_zero k ha.ne'
  have hc : a ^ k / a * (a * (a ^ k)⁻¹) = 1 := by
    field_simp [ha.ne', hp]
  calc
    V k = (a ^ k / a) * (a * (a ^ k)⁻¹ * V k) := by
      rw [← mul_assoc, hc, one_mul]
    _ ≤ (a ^ k / a) * (a * V 0) :=
      mul_le_mul_of_nonneg_left hv (le_of_lt (div_pos (pow_pos ha k) ha))
    _ = a ^ k * V 0 := by rw [← mul_assoc, div_mul_cancel₀ _ ha.ne']

theorem solution {nξ d nζ nz : ℕ}
    (A : Matrix (Fin nξ) (Fin nξ) ℝ) (B : Matrix (Fin nξ) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin nξ) ℝ) (Ψ : IQCFilter d nζ nz)
    (M : Matrix (Fin nz) (Fin nz) ℝ) (hM : M.IsSymm)
    (φ : (ℕ → Fin d → ℝ) → (ℕ → Fin d → ℝ))
    (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (ξs : Fin nξ → ℝ) (ζs : Fin nζ → ℝ) (ys us : Fin d → ℝ) (zs : Fin nz → ℝ)
    (h38a : ξs = A *ᵥ ξs + B *ᵥ us) (h38b : ys = C *ᵥ ξs)
    (h38c : ζs = Ψ.AΨ *ᵥ ζs + Ψ.ByΨ *ᵥ ys + Ψ.BuΨ *ᵥ us)
    (h38d : zs = Ψ.CΨ *ᵥ ζs + Ψ.DyΨ *ᵥ ys + Ψ.DuΨ *ᵥ us)
    (hIQC : IsRhoHardIQC φ Ψ M ρ ys us ζs zs)
    (P : Matrix (Fin nξ ⊕ Fin nζ) (Fin nξ ⊕ Fin nζ) ℝ) (hP : P.PosDef)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hLMI : (-(lmiMat A B C Ψ M P lam ρ)).PosSemidef)
    (ξ : ℕ → Fin nξ → ℝ)
    (hξ : ∀ k, ξ (k + 1) = A *ᵥ ξ k + B *ᵥ φ (fun j => C *ᵥ ξ j) k) :
    ∀ k : ℕ,
      qf P (Sum.elim (ξ k) (psiState Ψ ζs (fun j => C *ᵥ ξ j) (φ (fun j => C *ᵥ ξ j)) k) -
          Sum.elim ξs ζs) ≤
        ρ ^ (2 * k) *
          qf P (Sum.elim (ξ 0) (psiState Ψ ζs (fun j => C *ᵥ ξ j) (φ (fun j => C *ᵥ ξ j)) 0) -
            Sum.elim ξs ζs)  := by
  let y : ℕ → Fin d → ℝ := fun j => C *ᵥ ξ j
  let u : ℕ → Fin d → ℝ := φ y
  let x : ℕ → Fin nξ ⊕ Fin nζ → ℝ :=
    fun k => Sum.elim (ξ k) (psiState Ψ ζs y u k)
  let xs : Fin nξ ⊕ Fin nζ → ℝ := Sum.elim ξs ζs
  let z : ℕ → Fin nz → ℝ := psiOut Ψ ζs y u
  have hxz := state_eq A B C Ψ ζs ξ u hξ
  have hxs : xs = Ahat A C Ψ *ᵥ xs + Bhat B Ψ *ᵥ us := by
    funext i
    cases i with
    | inl i =>
      simpa [xs, Ahat, Bhat, fromBlocks_mulVec] using congrFun h38a i
    | inr i =>
      simpa [xs, Ahat, Bhat, fromBlocks_mulVec, h38b, mulVec_mulVec,
        add_comm, add_left_comm, add_assoc] using congrFun h38c i
  have hzs : zs = Chat C Ψ *ᵥ xs + Dhat Ψ *ᵥ us := by
    simpa [xs, Chat, Dhat, fromCols_mulVec_sumElim, h38b, mulVec_mulVec,
      add_comm, add_left_comm, add_assoc] using h38d
  have hstep : ∀ k : ℕ,
      qf P (x (k + 1) - xs) - ρ ^ 2 * qf P (x k - xs) +
        lam * qf M (z k - zs) ≤ 0 := by
    intro k
    have h := iqc_step A B C Ψ M P lam ρ hLMI xs us zs hxs hzs (x k) (u k)
    have hx : x (k + 1) = Ahat A C Ψ *ᵥ x k + Bhat B Ψ *ᵥ u k := (hxz k).1
    have hz : z k = Chat C Ψ *ᵥ x k + Dhat Ψ *ᵥ u k := (hxz k).2
    simpa only [← hx, ← hz] using h
  have hsum : ∀ k : ℕ,
      0 ≤ ∑ t ∈ Finset.range k, ((ρ ^ 2) ^ t)⁻¹ * qf M (z t - zs) := by
    intro k
    cases k with
    | zero => simp
    | succ k =>
      simpa only [← pow_mul] using hIQC.2.2 y k
  have hb := weighted_decay (ρ ^ 2) (pow_pos hρ0 2)
    (fun k => qf P (x k - xs)) (fun k => qf M (z k - zs)) lam hlam hstep hsum
  intro k
  simpa only [x, xs, y, u, ← pow_mul] using hb k

#print axioms solution
