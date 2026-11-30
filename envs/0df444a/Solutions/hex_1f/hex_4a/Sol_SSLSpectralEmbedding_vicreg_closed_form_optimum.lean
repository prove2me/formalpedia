-- Prove2me | solution 1 for SSLSpectralEmbedding.vicreg_closed_form_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T17:33:37.249368+00:00
-- url     : https://prove2.me/submissions/0471792b-0c20-4a6f-b1cc-3d89573c7da6

import Mathlib
import Definitions.hex_ae.hex_34.Def_SSLSpectralEmbedding_Basic

open Matrix

namespace SSLSpectralEmbedding

theorem _root_.solution {N K : ℕ} (hKN : K ≤ N) (α γ : ℝ) (hα : 0 < α) (hγ : 0 ≤ γ)
    (G : Matrix (Fin N) (Fin N) ℝ) (hG : IsRelationMatrix G)
    (P : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) (hP : IsDescEigendecomp (vicMat α γ G) P lam)
    (hlam : ∀ k : Fin K, 0 ≤ lam (Fin.castLE hKN k)) :
    (∀ Z : Matrix (Fin N) (Fin K) ℝ,
      vicLossSq α α γ G (vicOpt P lam hKN) ≤ vicLossSq α α γ G Z) ∧
    vicLossSq α α γ G (vicOpt P lam hKN) = α * (K - ∑ k : Fin K, lam (Fin.castLE hKN k) ^ 2) := by
  classical
  rcases hP with ⟨horth, hdiag, hsort⟩
  let idx := Fin.castLE hKN
  let scale (k : Fin K) := Real.sqrt (lam (idx k) * N)
  have hs (k : Fin K) : scale k ^ 2 = lam (idx k) * N :=
    Real.sq_sqrt (mul_nonneg (hlam k) (Nat.cast_nonneg N))
  have gram (j k : Fin K) :
      ((vicOpt P lam hKN)ᵀ * vicOpt P lam hKN) j k =
        if j = k then lam (idx k) * N else 0 := by
    have h := congrFun (congrFun horth (idx j)) (idx k)
    change (∑ i, (P i (idx j) * scale j) * (P i (idx k) * scale k)) = _
    calc
      _ = (∑ i, P i (idx j) * P i (idx k)) * (scale j * scale k) := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by
        change (∑ i, P i (idx j) * P i (idx k)) = _ at h
        rw [h, Matrix.one_apply]
        by_cases hj : j = k
        · subst j; simp [← pow_two, hs]
        · have hi : idx j ≠ idx k := fun he => hj (Fin.ext (congrArg (fun x : Fin N => x.val) he))
          simp [hi, hj]
  have de_vec {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (hsym : ∀ i j, G j i = G i j)
      (z : Fin n → ℝ) :
      ∑ i, ∑ j, G i j * (z i - z j) ^ 2 =
        2 * ∑ j, (∑ i, z i * laplacian G i j) * z j := by
    have hL : ∀ j, (∑ i, z i * laplacian G i j) = z j * (∑ i, G j i) - ∑ i, z i * G i j := by
      intro j
      simp only [laplacian, degMat, Matrix.sub_apply, Matrix.diagonal_apply, mul_sub,
        Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [hL]
    have e1 : ∀ i j, G i j * (z i - z j) ^ 2 =
        G i j * z i ^ 2 + G i j * z j ^ 2 - 2 * (z i * G i j * z j) := by intros; ring
    simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have e2 : ∑ i, ∑ j, G i j * z j ^ 2 = ∑ i, ∑ j, G i j * z i ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      rw [hsym]
    have e3 : ∑ j, (∑ i, z i * G i j) * z j = ∑ i, ∑ j, z i * G i j * z j := by
      simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    have e4 : ∑ j, z j * (∑ i, G j i) * z j = ∑ i, ∑ j, G i j * z i ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [e2, e3, e4]
    have e5 : ∑ i, ∑ j, 2 * (z i * G i j * z j) = 2 * ∑ i, ∑ j, z i * G i j * z j := by
      simp only [Finset.mul_sum]
    rw [e5]; ring

  have energy {n k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
      (hG : IsRelationMatrix G) (Z : Matrix (Fin n) (Fin k) ℝ) :
      pairSum G Z = 2 * (Zᵀ * laplacian G * Z).trace := by
    have hsym : ∀ i j, G j i = G i j := fun i j => by
      have := hG.1; have h := congrFun (congrFun this i) j
      simpa [Matrix.transpose_apply] using h
    unfold pairSum
    have e : ∀ i j, G i j * ∑ k, (Z i k - Z j k) ^ 2 = ∑ k, G i j * (Z i k - Z j k) ^ 2 :=
      fun i j => Finset.mul_sum _ _ _
    simp only [e]
    have e' : ∑ i, ∑ j, ∑ k, G i j * (Z i k - Z j k) ^ 2 =
        ∑ k, ∑ i, ∑ j, G i j * (Z i k - Z j k) ^ 2 := by
      calc ∑ i, ∑ j, ∑ k, G i j * (Z i k - Z j k) ^ 2
          = ∑ i, ∑ k, ∑ j, G i j * (Z i k - Z j k) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ k, ∑ i, ∑ j, G i j * (Z i k - Z j k) ^ 2 := Finset.sum_comm
    rw [e']
    have ht : (Zᵀ * laplacian G * Z).trace =
        ∑ k, ∑ j, (∑ i, Z i k * laplacian G i j) * Z j k := by
      simp [Matrix.trace, Matrix.mul_apply]
    rw [ht, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => de_vec G hsym (fun i => Z i k))
  by_cases hk : K = 0
  · subst K; simp [vicLossSq, covTerm, invTerm, pairSum]
  · have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have eig : vicMat α γ G * P = P * diagonal lam := by
      rw [hdiag, Matrix.mul_assoc, horth, Matrix.mul_one]
    have colsum (j : Fin N) : ∑ i, vicMat α γ G i j = 0 := by
      have sym (i : Fin N) : G i j = G j i := congrFun (congrFun hG.1 j) i
      simp [vicMat, centering, laplacian, degMat, Matrix.one_apply, Matrix.diagonal_apply,
        Finset.sum_sub_distrib, ← Finset.mul_sum, sym, hn]
    have zeroMean (k : Fin K) : ∑ i, vicOpt P lam hKN i k = 0 := by
      by_cases hz : lam (idx k) = 0
      · simp [vicOpt, ← show Fin.castLE hKN k = idx k from rfl, idx] at hz ⊢
        simp [hz]
      · have ht := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => ∑ i, M i (idx k)) eig
        simp only [Matrix.mul_diagonal] at ht
        simp only [Matrix.mul_apply] at ht
        rw [Finset.sum_comm] at ht
        simp only [← Finset.sum_mul, colsum, zero_mul, Finset.sum_const_zero] at ht
        have hh := (mul_eq_zero.mp ht.symm).resolve_right hz
        change (∑ i, P i (idx k) * scale k) = 0
        rw [← Finset.sum_mul, hh, zero_mul]
    let Q := vicOpt P lam hKN
    have centered : centering N * Q = Q := by
      unfold centering; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self]
      ext i k; simp [Matrix.mul_apply, ← Finset.mul_sum, Q, zeroMean]
    have covariance (j k : Fin K) : cov Q j k = if j = k then lam (idx k) else 0 := by
      unfold cov; rw [Matrix.mul_assoc, centered, Matrix.smul_apply, smul_eq_mul, gram]
      split <;> field_simp <;> simp
    have ev (i : Fin N) (k : Fin K) : (vicMat α γ G * Q) i k = Q i k * lam (idx k) := by
      have e := congrFun (congrFun eig i) (idx k)
      rw [Matrix.mul_diagonal, Matrix.mul_apply] at e
      change (∑ j, vicMat α γ G i j * (P j (idx k) * scale k)) = _
      simp_rw [← mul_assoc, ← Finset.sum_mul, e]
      change _ = P i (idx k) * scale k * lam (idx k)
      ring
    have diag (k : Fin K) :
        (γ / α) * (Qᵀ * laplacian G * Q) k k =
          lam (idx k) * N * (1 - lam (idx k)) := by
      have ex : (Qᵀ * (vicMat α γ G * Q)) k k = ((Qᵀ * Q) k k) * lam (idx k) := by
        change (∑ i, Q i k * (vicMat α γ G * Q) i k) = (∑ i, Q i k * Q i k) * _
        simp_rw [ev, ← mul_assoc, ← Finset.sum_mul]
      unfold vicMat at ex
      rw [Matrix.sub_mul, Matrix.smul_mul, centered, Matrix.mul_sub, Matrix.mul_smul,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← Matrix.mul_assoc, gram, if_pos rfl] at ex
      linarith
    have iv : invTerm γ G Q = α * ∑ k, lam (idx k) * (1 - lam (idx k)) * 2 := by
      unfold invTerm; rw [energy G hG, Matrix.trace]
      simp only [Matrix.diag]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have e := diag k
      field_simp [hα.ne', hn] at e ⊢
      nlinarith only [e]
    have value : vicLossSq α α γ G Q = α * (K - ∑ k : Fin K, lam (idx k)^2) := by
      unfold vicLossSq covTerm
      simp only [covariance, if_pos rfl, iv]
      have off (i j : Fin K) : (if j = i then 0 else (if i = j then lam (idx j) else 0)^2) = 0 := by
        by_cases h : j = i <;> simp [h, Ne.symm]
      simp only [off, Finset.sum_const_zero, mul_zero, add_zero, ← mul_add]
      congr 1
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ k : Fin K, (1 - lam (idx k)^2) := Finset.sum_congr rfl (fun i _ => by simp only [if_true]; ring)
        _ = _ := by simp [Finset.sum_sub_distrib, idx]
    refine ⟨?_, value⟩
    intro Z
    change vicLossSq α α γ G Q ≤ _
    rw [value]
    let w (i : Fin N) := (max 0 (lam i))^2
    let cut := idx ⟨K-1, by omega⟩
    have top (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1)
        (mass : ∑ i, v i ≤ K) : ∑ i, w i * v i ≤ ∑ k : Fin K, lam (idx k)^2 := by
      let A := Finset.univ.map (Fin.castLEEmb hKN)
      have mem (i : Fin N) : i ∈ A ↔ i.val < K := by
        constructor
        · intro h; obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h; subst i; exact j.isLt
        · intro h; exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩
      have dec : Antitone w := by
        intro i j h
        exact pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left _ (hsort h)) _
      have h (i : Fin N) : (w i - w cut) * v i ≤ (if i ∈ A then w i - w cut else 0) := by
        by_cases hi : i ∈ A
        · rw [if_pos hi]; have hh := (mem i).mp hi
          have hc : i ≤ cut := by change i.val ≤ K-1; omega
          nlinarith only [mul_nonneg (sub_nonneg.mpr (dec hc)) (sub_nonneg.mpr (hv1 i))]
        · rw [if_neg hi]; have hh := mt (mem i).mpr hi
          have hc : cut ≤ i := by change K-1 ≤ i.val; omega
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (dec hc)) (hv i)
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
      have rhs : (∑ i : Fin N, if i ∈ A then w i - w cut else 0) =
          (∑ k : Fin K, lam (idx k)^2) - K * w cut := by
        rw [← Finset.sum_filter]; simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, A, Finset.sum_map]
        simp [w, idx, hlam, Finset.sum_sub_distrib]
      rw [rhs] at hh
      linarith [mul_le_mul_of_nonneg_left mass (sq_nonneg (max 0 (lam cut)))]
    have spectralBound (U : Matrix (Fin N) (Fin N) ℝ) (u : Fin N → ℝ)
        (hu : ∀ j, 0 ≤ u j) (h₁ : Uᵀ * U = 1) (h₂ : U * Uᵀ = 1)
        (card : Fintype.card {j // u j ≠ 0} ≤ K) :
        -(∑ k : Fin K, lam (idx k)^2) ≤
          ∑ i, ∑ j, (U i j)^2 * (u j ^ 2 - 2 * lam i * u j) := by
      let s := Finset.univ.filter (fun j => u j ≠ 0)
      let v (i : Fin N) := ∑ j ∈ s, (U i j)^2
      have hcol (j : Fin N) : (∑ i, (U i j)^2) = 1 := by
        simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun h₁ j) j
      have hrow (i : Fin N) : (∑ j, (U i j)^2) = 1 := by
        simpa [Matrix.mul_apply, pow_two] using congrFun (congrFun h₂ i) i
      have hm : ∑ i, v i ≤ K := by
        dsimp [v]; rw [Finset.sum_comm]; simp only [hcol, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (by simpa [s, Fintype.card_subtype] using card : s.card ≤ K)
      have hb := top v (fun i => Finset.sum_nonneg fun j _ => sq_nonneg _) (fun i => by
        rw [← hrow i]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => sq_nonneg _)) hm
      have point (i j : Fin N) : -(if j ∈ s then w i * (U i j)^2 else 0) ≤
          (U i j)^2 * (u j ^ 2 - 2 * lam i * u j) := by
        by_cases hz : u j = 0
        · simp [s, hz]
        · simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, hz, not_false_eq_true, if_true]
          have e : -(w i) ≤ u j ^ 2 - 2 * lam i * u j := by
            dsimp [w]; rcases le_total 0 (lam i) with h|h
            · rw [max_eq_right h]; nlinarith [sq_nonneg (u j - lam i)]
            · rw [max_eq_left h]; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (hu j), sq_nonneg (u j)]
          rw [if_pos hz]
          linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (U i j))]
      have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => point i j
      simp only [Finset.sum_neg_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.mul_sum] at he
      linarith
    let H := centering N
    let M := vicMat α γ G
    let a := 1 / (N : ℝ)
    let C := Pᵀ * (H * Z)
    let S := a • (C * Cᵀ)
    have pa : P * Pᵀ = 1 := mul_eq_one_comm.mp horth
    have ht : Hᵀ = H := by unfold H centering; rw [Matrix.transpose_sub, Matrix.transpose_one]; rfl
    have idem : H * H = H := by
      let O : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun _ _ => a
      have oo : O * O = O := by ext i j; simp [O, a, Matrix.mul_apply, ← mul_assoc, hn]
      change (1 - O) * (1 - O) = 1 - O
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, oo, sub_self, sub_zero]
    have hM : H * M = M := by
      unfold H centering; rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_self]
      ext i j; simp [M, Matrix.mul_apply, ← Finset.mul_sum, colsum]
    have mt : Mᵀ = M := by
      change (vicMat α γ G)ᵀ = vicMat α γ G; rw [hdiag]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
    have mh : M * H = M := by simpa [Matrix.transpose_mul, mt, ht] using congrArg Matrix.transpose hM
    have cgram : Cᵀ * C = Zᵀ * H * Z := by
      calc
        _ = Zᵀ * (H * (P * Pᵀ) * H) * Z := by simp [C, Matrix.transpose_mul, ht, Matrix.mul_assoc]
        _ = _ := by rw [pa, Matrix.mul_one, idem]
    have cross : Cᵀ * diagonal lam * C = Zᵀ * M * Z := by
      calc
        _ = Zᵀ * (H * (P * diagonal lam * Pᵀ) * H) * Z := by simp [C, Matrix.transpose_mul, ht, Matrix.mul_assoc]
        _ = _ := by rw [← hdiag]; change Zᵀ * (H * M * H) * Z = _; rw [hM, mh]
    have covgram : cov Z = a • (Cᵀ * C) := by rw [cgram]; rfl
    have hps : S.PosSemidef := by
      have hp := Matrix.posSemidef_self_mul_conjTranspose C
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
      exact hp.smul (show 0 ≤ a by dsimp [a]; positivity)
    let u := hps.1.eigenvalues
    let U : Matrix (Fin N) (Fin N) ℝ := hps.1.eigenvectorUnitary
    have ut : Uᵀ * U = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hps.1.eigenvectorUnitary
    have tu := mul_eq_one_comm.mp ut
    have spec : S = U * diagonal u * Uᵀ := by
      simpa [U, u, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hps.1.spectral_theorem
    have rank : Fintype.card {j // u j ≠ 0} ≤ K := by
      have iso : diagonal u = Uᵀ * S * U := by
        rw [spec]
        simp only [← Matrix.mul_assoc, ut, Matrix.one_mul]
        rw [Matrix.mul_assoc, ut, Matrix.mul_one]
      rw [← Matrix.rank_diagonal, iso]
      apply (Matrix.rank_mul_le_left _ _).trans
      apply (Matrix.rank_mul_le_right _ _).trans
      change (a • (C * Cᵀ)).rank ≤ K
      rw [← Matrix.smul_mul]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    have bound := spectralBound U u (fun i => hps.eigenvalues_nonneg i) ut tu rank
    have trace2 : (S * S).trace = ∑ j, u j ^ 2 := by
      have e : S * S = U * (diagonal u * diagonal u) * Uᵀ := by
        rw [spec]
        calc
          _ = U * diagonal u * (Uᵀ * U) * diagonal u * Uᵀ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [ut, Matrix.mul_one, Matrix.mul_assoc U]
      rw [e, Matrix.trace_mul_cycle, ut, Matrix.one_mul]
      simp [Matrix.diagonal_mul_diagonal, pow_two, Pi.mul_def]
    have trcross : (diagonal lam * S).trace = ∑ i, ∑ j, U i j ^ 2 * (lam i * u j) := by
      rw [spec]; unfold Matrix.trace
      apply Finset.sum_congr rfl; intro i _
      rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Matrix.mul_diagonal, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have e2 : (∑ i, ∑ j, U i j ^ 2 * u j ^ 2) = ∑ j, u j ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [← Finset.sum_mul]
      have hh := congrFun (congrFun ut j) j
      simp [Matrix.mul_apply, ← pow_two] at hh
      rw [hh, one_mul]
    have bnd : -(∑ k : Fin K, lam (idx k)^2) ≤ (S*S).trace - 2 * (diagonal lam * S).trace := by
      rw [trace2, trcross]
      simp only [mul_sub, Finset.sum_sub_distrib, e2] at bound
      convert bound using 1
      simp only [Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _; ring
    have qt : ((cov Z) * (cov Z)).trace = (S * S).trace := by
      rw [covgram]
      simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
      congr 2; simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm Cᵀ (C * Cᵀ * C)
    have lin : (diagonal lam * S).trace = (cov Z).trace -
        (γ / (α * N)) * (Zᵀ * laplacian G * Z).trace := by
      have e : (diagonal lam * S).trace = a * (Zᵀ * M * Z).trace := by
        rw [← cross]
        simp only [S, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        congr 1
        simpa only [Matrix.mul_assoc] using (Matrix.trace_mul_comm Cᵀ (diagonal lam * C)).symm
      rw [e]
      simp only [M, vicMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, cov, a]
      ring
    let V := cov Z
    have sym : Vᵀ = V := by simp [V, covgram, Matrix.transpose_mul]
    have splitrow (i : Fin K) : (1 - V i i)^2 + (∑ j, if j = i then 0 else V i j^2) =
        1 - 2 * V i i + ∑ j, V i j^2 := by
      have e (j : Fin K) : (if j = i then 0 else V i j ^ 2) =
          V i j ^ 2 - (if j = i then V i j ^ 2 else 0) := by split <;> simp_all only [sub_self, sub_zero]
      simp_rw [e, Finset.sum_sub_distrib]; simp; ring
    have expn := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => splitrow i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum] at expn
    have norm : (∑ i, ∑ j, V i j ^ 2) = (V * V).trace := by
      conv_rhs => enter [1, 2]; rw [← sym]
      simp [Matrix.trace, Matrix.mul_apply, pow_two]
    rw [norm, qt] at expn
    change (∑ i, (1 - V i i)^2) + _ = (K : ℝ) - 2 * (cov Z).trace + _ at expn
    rw [lin] at bnd
    unfold vicLossSq covTerm invTerm
    rw [energy G hG]
    have coef : α * (γ / (α * (N : ℝ))) = γ / N := by field_simp
    change _ ≤ α * (∑ i, (1 - V i i)^2) + α * (∑ i, ∑ j, if j = i then 0 else V i j^2) + _
    linear_combination (norm := ring_nf) -α * expn + α * bnd + 2 * (Zᵀ * laplacian G * Z).trace * coef
    exact le_rfl

end SSLSpectralEmbedding
