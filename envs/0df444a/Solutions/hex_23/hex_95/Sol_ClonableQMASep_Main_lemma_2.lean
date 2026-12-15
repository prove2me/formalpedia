-- Prove2me | solution 1 for ClonableQMASep.Main.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:01:23.417296+00:00
-- url     : https://prove2.me/submissions/f0566755-15e0-47bb-856d-e23257488b93

import Definitions.hex_52.hex_e4.Def_ClonableQMASep_Main_Channels

set_option autoImplicit false

open scoped ComplexConjugate Matrix ComplexOrder

set_option linter.unusedSectionVars false

namespace L2

open ClonableQMASep.Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma U_facts {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hX.eigenvectorUnitary : Matrix ι ι ℂ) = 1 ∧
    (hX.eigenvectorUnitary : Matrix ι ι ℂ) * (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 ∧
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  refine ⟨?_, ?_, ?_⟩
  · have := Matrix.mem_unitaryGroup_iff'.mp (hX.eigenvectorUnitary).2
    simpa [Matrix.star_eq_conjTranspose] using this
  · have := Matrix.mem_unitaryGroup_iff.mp (hX.eigenvectorUnitary).2
    simpa [Matrix.star_eq_conjTranspose] using this
  · conv_lhs => rw [hX.spectral_theorem]
    simp [Matrix.star_eq_conjTranspose, Function.comp_def]

lemma tn_herm (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    traceNorm X = ∑ i, |hX.eigenvalues i| := by
  obtain ⟨h1, h2, h3⟩ := U_facts hX
  set U := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  set hB := Matrix.isHermitian_conjTranspose_mul_self X
  have hcp : (Xᴴ * X).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (((hX.eigenvalues i ^ 2 : ℝ)) : ℂ)) := by
    have e : Xᴴ * X = U * (Matrix.diagonal (fun i => ((hX.eigenvalues i ^ 2 : ℝ) : ℂ))) * Uᴴ := by
      rw [hX.eq]
      conv_lhs => rw [h3]
      have : U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ *
          (U * Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * Uᴴ) =
          U * (Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [this, h1, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      congr 3; ext i; push_cast; ring
    rw [e, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hroots := hB.roots_charpoly_eq_eigenvalues
  rw [hcp, Polynomial.roots_prod] at hroots
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hroots
    have := congrArg (fun m : Multiset ℂ => (m.map (fun z => Real.sqrt z.re)).sum) hroots
    simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re, Complex.ofReal_re] at this
    unfold traceNorm
    rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
    have e1 : (Multiset.map (fun x => Real.sqrt ((RCLike.ofReal (hB.eigenvalues x) : ℂ)).re)
        Finset.univ.val) = Multiset.map (fun i => Real.sqrt (hB.eigenvalues i)) Finset.univ.val := by
      apply Multiset.map_congr rfl; intro i _; simp
    have e2 : Multiset.map (fun x => Real.sqrt (hX.eigenvalues x ^ 2)) Finset.univ.val =
        Multiset.map (fun i => |hX.eigenvalues i|) Finset.univ.val := by
      apply Multiset.map_congr rfl; intro i _; exact Real.sqrt_sq_eq_abs _
    rw [e1, e2] at this
    exact this.symm
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

lemma upper (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (S : Matrix ι ι ℂ)
    (hS1 : (1 - S).PosSemidef) (hS2 : (1 + S).PosSemidef) :
    (Matrix.trace (X * S)).re ≤ ∑ i, |hX.eigenvalues i| := by
  obtain ⟨h1, h2, h3⟩ := U_facts hX
  set U := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))
  set M := Uᴴ * S * U
  have htr : Matrix.trace (X * S) = Matrix.trace (D * M) := by
    rw [h3, show U * D * Uᴴ * S = U * (D * Uᴴ * S) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [M, Matrix.mul_assoc]
  have hM1 : (1 - M).PosSemidef := by
    have := hS1.conjTranspose_mul_mul_same U
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1] at this
  have hM2 : (1 + M).PosSemidef := by
    have := hS2.conjTranspose_mul_mul_same U
    rwa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1] at this
  rw [htr, Matrix.trace, Complex.re_sum]
  apply Finset.sum_le_sum
  intro i _
  have a1 := hM1.diag_nonneg (i := i)
  have a2 := hM2.diag_nonneg (i := i)
  rw [Complex.nonneg_iff] at a1 a2
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply_eq, Complex.sub_re,
    Complex.add_re, Complex.one_re] at a1 a2
  simp only [Matrix.diag, D, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hb : |(M i i).re| ≤ 1 := abs_le.mpr ⟨by linarith [a2.1], by linarith [a1.1]⟩
  calc hX.eigenvalues i * (M i i).re ≤ |hX.eigenvalues i * (M i i).re| := le_abs_self _
    _ = |hX.eigenvalues i| * |(M i i).re| := abs_mul _ _
    _ ≤ |hX.eigenvalues i| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := mul_one _

lemma attain (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    ∃ S : Matrix ι ι ℂ, (1 - S).PosSemidef ∧ (1 + S).PosSemidef ∧
      (Matrix.trace (X * S)).re = ∑ i, |hX.eigenvalues i| := by
  obtain ⟨h1, h2, h3⟩ := U_facts hX
  set U := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  set D := Matrix.diagonal (fun i => ((hX.eigenvalues i : ℝ) : ℂ))
  let sg : ℝ → ℝ := fun x => if 0 ≤ x then 1 else -1
  let E := Matrix.diagonal (fun i => ((sg (hX.eigenvalues i) : ℝ) : ℂ))
  refine ⟨U * E * Uᴴ, ?_, ?_, ?_⟩
  · have : (1 : Matrix ι ι ℂ) - U * E * Uᴴ =
        U * Matrix.diagonal (fun i => ((1 - sg (hX.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [← h2]
      rw [show U * Uᴴ = U * 1 * Uᴴ by rw [Matrix.mul_one], ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2
      rw [Matrix.diagonal_one.symm, Matrix.diagonal_sub]; congr 1; ext i; push_cast; ring
    rw [this]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real]
    simp only [sg]; split_ifs <;> norm_num
  · have : (1 : Matrix ι ι ℂ) + U * E * Uᴴ =
        U * Matrix.diagonal (fun i => ((1 + sg (hX.eigenvalues i) : ℝ) : ℂ)) * Uᴴ := by
      conv_lhs => rw [← h2]
      rw [show U * Uᴴ = U * 1 * Uᴴ by rw [Matrix.mul_one], ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2
      rw [Matrix.diagonal_one.symm, Matrix.diagonal_add]; congr 1; ext i; push_cast; ring
    rw [this]
    apply Matrix.PosSemidef.mul_mul_conjTranspose_same
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    rw [Complex.zero_le_real]
    simp only [sg]; split_ifs <;> norm_num
  · have : X * (U * E * Uᴴ) = U * (D * E) * Uᴴ := by
      rw [h3]
      have : U * D * Uᴴ * (U * E * Uᴴ) = U * (D * (Uᴴ * U) * E) * Uᴴ := by
        simp only [Matrix.mul_assoc]
      rw [this, h1, Matrix.mul_one]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h1, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sg]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (not_le.mp h)]

lemma tn_triangle (A B : Matrix ι ι ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨S, hS1, hS2, hS⟩ := attain (A + B) (hA.add hB)
  rw [tn_herm _ (hA.add hB), tn_herm _ hA, tn_herm _ hB, ← hS, Matrix.add_mul, Matrix.trace_add,
    Complex.add_re]
  exact add_le_add (upper A hA S hS1 hS2) (upper B hB S hS1 hS2)

end L2

namespace L2C

open ClonableQMASep.Main L2

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma ch_sub (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (hΦ : IsChannel Φ) (a b : Matrix ι ι ℂ) :
    Φ (a - b) = Φ a - Φ b := by
  obtain ⟨m, K, _, hK⟩ := hΦ
  rw [hK, hK, hK, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_sub, Matrix.sub_mul]

lemma ch_herm (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (hΦ : IsChannel Φ) (a : Matrix ι ι ℂ)
    (ha : a.IsHermitian) : (Φ a).IsHermitian := by
  obtain ⟨m, K, _, hK⟩ := hΦ
  rw [hK]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, ha.eq,
    Matrix.mul_assoc]

lemma ch_contr (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (hΦ : IsChannel Φ) (a : Matrix ι ι ℂ)
    (ha : a.IsHermitian) : traceNorm (Φ a) ≤ traceNorm a := by
  have hΦa := ch_herm Φ hΦ a ha
  obtain ⟨S, hS1, hS2, hS⟩ := attain (Φ a) hΦa
  obtain ⟨m, K, hKK, hK⟩ := hΦ
  set S' := ∑ k, (K k)ᴴ * S * K k
  have htr : Matrix.trace (Φ a * S) = Matrix.trace (a * S') := by
    rw [hK, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show K k * a * (K k)ᴴ * S = K k * (a * (K k)ᴴ * S) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h1 : (1 - S').PosSemidef := by
    have : (1 : Matrix ι ι ℂ) - S' = ∑ k, (K k)ᴴ * (1 - S) * K k := by
      rw [← hKK, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [this]
    exact Matrix.posSemidef_sum _ fun k _ => hS1.conjTranspose_mul_mul_same _
  have h2 : (1 + S').PosSemidef := by
    have : (1 : Matrix ι ι ℂ) + S' = ∑ k, (K k)ᴴ * (1 + S) * K k := by
      rw [← hKK, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
    rw [this]
    exact Matrix.posSemidef_sum _ fun k _ => hS2.conjTranspose_mul_mul_same _
  rw [tn_herm _ hΦa, ← hS, htr, tn_herm _ ha]
  exact upper a ha S' h1 h2

end L2C

open ClonableQMASep.Main L2 L2C

lemma chain_herm (d e : ℕ → Type) [∀ t, Fintype (d t)] [∀ t, DecidableEq (d t)]
    [∀ t, Fintype (e t)] [∀ t, DecidableEq (e t)]
    (Φ : ∀ t, Matrix (d t) (d t) ℂ → Matrix (e t) (e t) ℂ)
    (Ψ : ∀ t, Matrix (e t) (e t) ℂ → Matrix (d (t + 1)) (d (t + 1)) ℂ)
    (hΦ : ∀ t, IsChannel (Φ t)) (hΨ : ∀ t, IsChannel (Ψ t))
    (ρ₀ : Matrix (d 0) (d 0) ℂ) (hρ₀ : ρ₀.IsHermitian) :
    ∀ t, (chainState Φ Ψ ρ₀ t).IsHermitian := by
  intro t
  induction t with
  | zero => exact hρ₀
  | succ t ih => exact ch_herm _ (hΨ t) _ (ch_herm _ (hΦ t) _ ih)

theorem solution (T : ℕ) (d e : ℕ → Type) [∀ t, Fintype (d t)] [∀ t, DecidableEq (d t)]
    [∀ t, Fintype (e t)] [∀ t, DecidableEq (e t)]
    (Φ Φt : ∀ t, Matrix (d t) (d t) ℂ → Matrix (e t) (e t) ℂ)
    (Ψ : ∀ t, Matrix (e t) (e t) ℂ → Matrix (d (t + 1)) (d (t + 1)) ℂ)
    (hΦ : ∀ t, IsChannel (Φ t)) (hΦt : ∀ t, IsChannel (Φt t)) (hΨ : ∀ t, IsChannel (Ψ t))
    (ρ₀ : Matrix (d 0) (d 0) ℂ) (hρ₀ : IsDensity ρ₀) (ε : ℕ → ℝ)
    (hε : ∀ t, t < T →
      traceDist (Φ t (chainState Φt Ψ ρ₀ t)) (Φt t (chainState Φt Ψ ρ₀ t)) ≤ ε t) :
    traceDist (chainState Φ Ψ ρ₀ T) (chainState Φt Ψ ρ₀ T) ≤ ∑ t ∈ Finset.range T, ε t := by
  have hH := chain_herm d e Φ Ψ hΦ hΨ ρ₀ hρ₀.1.1
  have hHt := chain_herm d e Φt Ψ hΦt hΨ ρ₀ hρ₀.1.1
  have key : ∀ k, k ≤ T → traceNorm (chainState Φ Ψ ρ₀ k - chainState Φt Ψ ρ₀ k) ≤
      2 * ∑ t ∈ Finset.range k, ε t := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : chainState Φ Ψ ρ₀ 0 - chainState Φt Ψ ρ₀ 0 = 0 := sub_self _
      have hz : (0 : Matrix (d 0) (d 0) ℂ).IsHermitian := Matrix.isHermitian_zero
      rw [h0, tn_herm 0 hz, hz.eigenvalues_eq_zero_iff.mpr rfl]
      simp
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hεk := hε k (by omega)
      unfold traceDist at hεk
      simp only [chainState]
      set a := chainState Φ Ψ ρ₀ k
      set b := chainState Φt Ψ ρ₀ k
      rw [← ch_sub _ (hΨ k)]
      have hd : (Φ k a - Φt k b).IsHermitian :=
        (ch_herm _ (hΦ k) _ (hH k)).sub (ch_herm _ (hΦt k) _ (hHt k))
      refine (ch_contr _ (hΨ k) _ hd).trans ?_
      have e1 : Φ k a - Φt k b = Φ k (a - b) + (Φ k b - Φt k b) := by
        rw [ch_sub _ (hΦ k)]; abel
      rw [e1]
      refine (tn_triangle _ _ (ch_herm _ (hΦ k) _ ((hH k).sub (hHt k)))
        ((ch_herm _ (hΦ k) _ (hHt k)).sub (ch_herm _ (hΦt k) _ (hHt k)))).trans ?_
      have c1 := ch_contr _ (hΦ k) _ ((hH k).sub (hHt k))
      rw [Finset.sum_range_succ]
      linarith
  have := key T le_rfl
  unfold traceDist
  linarith
