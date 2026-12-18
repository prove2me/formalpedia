-- Prove2me | solution 1 for SFHeisGap.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:04:43.389891+00:00
-- url     : https://prove2.me/submissions/cf8790d1-9d13-455c-b9e6-76c6cd1e520f

import Mathlib
import Definitions.hex_a5.hex_86.Def_SFHeisGap_Hamiltonian
import Theorems.hex_c9.hex_88.Thm_SFHeisGap_fact_3
import Theorems.hex_f3.hex_3b.Thm_SFHeisGap_theorem_1_remark

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator InnerProductSpace

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace W18T1
open SFHeisGap Filter Topology

/-- `⊗_k M_k`: the operator with entries `∏_k (M_k)_{x_k y_k}`. -/
def prodOp {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => ∏ k, M k (x k) (y k)

theorem prodOp_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    prodOp M * prodOp N = prodOp (fun k => M k * N k) := by
  ext x y
  simp only [prodOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem prodOp_one {n : ℕ} : prodOp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [prodOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  congr 1
  exact propext funext_iff.symm

theorem prodOp_conjTranspose {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (prodOp M)ᴴ = prodOp (fun k => (M k)ᴴ) := by
  ext x y
  simp only [prodOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]


theorem onQubit_eq_prodOp {n : ℕ} (i : Fin n) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i U = prodOp (fun k => if k = i then U else 1) := by
  ext x y
  simp only [onQubit, prodOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_pos rfl]
  have hrest : ∏ k ∈ Finset.univ.erase i, (if k = i then U else 1) (x k) (y k) =
      ∏ k ∈ Finset.univ.erase i, (if x k = y k then (1 : ℂ) else 0) := by
    apply Finset.prod_congr rfl
    intro k hk
    rw [if_neg (Finset.ne_of_mem_erase hk), Matrix.one_apply]
  rw [hrest, Finset.prod_boole]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exfalso; apply h2; intro k hk; exact h1 k (Finset.ne_of_mem_erase hk)
  · exfalso; apply h1; intro k hk; exact h2 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
  · rw [mul_zero]


theorem onQubit_conjTranspose {n : ℕ} (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    (onQubit i P)ᴴ = onQubit i Pᴴ := by
  rw [onQubit_eq_prodOp, onQubit_eq_prodOp, prodOp_conjTranspose]
  congr 1
  funext k
  split_ifs <;> simp

theorem onQubit_comm {n : ℕ} (i j : Fin n) (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    onQubit i P * onQubit j Q = onQubit j Q * onQubit i P := by
  rw [onQubit_eq_prodOp, onQubit_eq_prodOp, prodOp_mul, prodOp_mul]
  congr 1
  funext k
  by_cases hi : k = i
  · subst hi; rw [if_pos rfl, if_neg hij]; simp
  · by_cases hj : k = j
    · subst hj; rw [if_neg hi, if_pos rfl]; simp
    · rw [if_neg hi, if_neg hj]

theorem herm_smul_real {n : ℕ} (r : ℝ) {A : QOp n} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_smul, hA]
  congr 1
  exact Complex.conj_ofReal r

theorem herm_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (P Q : Matrix (Fin 2) (Fin 2) ℂ)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) : (onQubit i P * onQubit j Q).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_mul, onQubit_conjTranspose, onQubit_conjTranspose, hP, hQ,
    onQubit_comm i j hij]

theorem herm_site {n : ℕ} (i : Fin n) (P : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.IsHermitian) :
    (onQubit i P).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [onQubit_conjTranspose, hP]

theorem pauliX_herm : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
theorem pauliY_herm : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY]
theorem pauliZ_herm : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]


theorem herm_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → QOp n)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian :=
  Finset.sum_induction f Matrix.IsHermitian (fun _ _ ha hb => ha.add hb)
    Matrix.isHermitian_zero hf


theorem ham_herm {n : ℕ} (D : HeisData n) : D.ham.IsHermitian := by
  unfold HeisData.ham
  apply Matrix.IsHermitian.sub
  · apply Matrix.IsHermitian.neg
    apply herm_sum
    intro p hp
    have hp' : p.1 < p.2 ∧ D.G.Adj p.1 p.2 := by
      classical
      simpa [HeisData.edges] using hp
    have hne : p.1 ≠ p.2 := ne_of_lt hp'.1
    unfold HeisData.bondTerm
    refine ((((Matrix.IsHermitian.add ?_ ?_).add ?_).add ?_).add ?_) <;> apply herm_smul_real <;>
      apply herm_pair _ _ hne <;>
      first | exact pauliX_herm | exact pauliY_herm | exact pauliZ_herm
  · apply herm_sum
    intro i _
    refine (Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_) <;> apply herm_smul_real <;>
      apply herm_site <;>
      first | exact pauliX_herm | exact pauliY_herm | exact pauliZ_herm

/-! ## Sorted eigenvalues -/

theorem sort_rev (s : Multiset ℝ) : (s.sort (· ≤ ·)).reverse = s.sort (· ≥ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort s (· ≤ ·)
  · exact Multiset.pairwise_sort s (· ≥ ·)
  · apply Multiset.coe_eq_coe.mp
    rw [Multiset.coe_reverse, Multiset.sort_eq, Multiset.sort_eq]

theorem map_re (s : Multiset ℂ) : s.map Complex.re = s.map (⇑RCLike.re) := by
  apply Multiset.map_congr rfl
  intro z _
  rfl

theorem eigLam_eq {n : ℕ} (M : QOp n) (hM : M.IsHermitian) (k : ℕ)
    (hk : k < Fintype.card (Fin n → Fin 2)) : eigLam M (k + 1) = hM.eigenvalues₀ ⟨k, hk⟩ := by
  unfold eigLam eigAsc
  rw [sort_rev, map_re, hM.sort_roots_charpoly_eq_eigenvalues₀, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]

theorem eigE_eq {n : ℕ} (M : QOp n) (hM : M.IsHermitian) (k : ℕ)
    (hk : k < Fintype.card (Fin n → Fin 2)) :
    eigE M (k + 1) = hM.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - k, by omega⟩ := by
  unfold eigE
  have : eigAsc M = (List.ofFn hM.eigenvalues₀).reverse := by
    unfold eigAsc
    rw [← List.reverse_reverse ((Multiset.map Complex.re M.charpoly.roots).sort (· ≤ ·)), sort_rev,
      map_re, hM.sort_roots_charpoly_eq_eigenvalues₀]
  rw [this, Nat.add_sub_cancel,
    List.getD_eq_getElem _ _ (by rw [List.length_reverse, List.length_ofFn]; exact hk),
    List.getElem_reverse, List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp only [List.length_ofFn]


/-! ## Non-degeneracy from a strict gap -/

theorem nondeg {n : ℕ} (H : QOp n) (hH : H.IsHermitian) (hN : 2 ≤ Fintype.card (Fin n → Fin 2))
    (hgap : eigE H 1 < eigE H 2) : Module.finrank ℂ (eigSpace H (eigE H 1)) = 1 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hH
  set b := hT.eigenvectorBasis finrank_euclideanSpace with hb
  have hE1 : eigE H 1 = hH.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - 0, by omega⟩ :=
    eigE_eq H hH 0 (by omega)
  have hE2 : eigE H 2 = hH.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - 1, by omega⟩ :=
    eigE_eq H hH 1 (by omega)
  set k0 : Fin (Fintype.card (Fin n → Fin 2)) := ⟨Fintype.card (Fin n → Fin 2) - 1 - 0, by omega⟩
    with hk0
  have hev : ∀ k, toEuclideanLin H (b k) = (hH.eigenvalues₀ k : ℂ) • b k := by
    intro k
    rw [hb, hT.apply_eigenvectorBasis]
    rfl
  have hne : ∀ k, k ≠ k0 → hH.eigenvalues₀ k ≠ eigE H 1 := by
    intro k hk
    have hk' : k.val ≤ Fintype.card (Fin n → Fin 2) - 1 - 1 := by
      have h1 := k.isLt
      have h2 : k.val ≠ Fintype.card (Fin n → Fin 2) - 1 - 0 := fun h => hk (Fin.ext h)
      omega
    have h2 : hH.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - 1, by omega⟩ ≤ hH.eigenvalues₀ k :=
      hH.eigenvalues₀_antitone (Fin.mk_le_of_le_val hk')
    rw [← hE2] at h2
    intro h
    linarith
  have hv0 : (b k0).ofLp ≠ 0 := by
    intro h
    have hn1 : ‖b k0‖ = 1 := b.orthonormal.1 k0
    have : b k0 = 0 := by
      have := congrArg (WithLp.toLp 2) h
      simpa using this
    rw [this, norm_zero] at hn1
    exact zero_ne_one hn1
  have hspan : eigSpace H (eigE H 1) = Submodule.span ℂ {(b k0).ofLp} := by
    apply le_antisymm
    · intro u hu
      rw [eigSpace, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hu
      set w : EuclideanSpace ℂ (Fin n → Fin 2) := WithLp.toLp 2 u with hw
      have hTw : toEuclideanLin H w = (eigE H 1 : ℂ) • w := by
        rw [Matrix.toEuclideanLin_apply, hw, hu]
        rfl
      have hcoef : ∀ k, k ≠ k0 → ⟪b k, w⟫_ℂ = 0 := by
        intro k hk
        have h1 : ⟪b k, toEuclideanLin H w⟫_ℂ = (hH.eigenvalues₀ k : ℂ) * ⟪b k, w⟫_ℂ := by
          rw [← hT (b k) w, hev k, inner_smul_left, Complex.conj_ofReal]
        rw [hTw, inner_smul_right] at h1
        have h3 : ((hH.eigenvalues₀ k : ℂ) - (eigE H 1 : ℂ)) * ⟪b k, w⟫_ℂ = 0 := by
          linear_combination -h1
        rcases mul_eq_zero.1 h3 with h | h
        · exfalso; apply hne k hk; exact_mod_cast sub_eq_zero.1 h
        · exact h
      have hsum := b.sum_repr' w
      rw [Finset.sum_eq_single k0 (fun k _ hk => by rw [hcoef k hk, zero_smul])
        (fun h => absurd (Finset.mem_univ k0) h)] at hsum
      rw [Submodule.mem_span_singleton]
      refine ⟨⟪b k0, w⟫_ℂ, ?_⟩
      have := congrArg WithLp.ofLp hsum
      rw [WithLp.ofLp_smul] at this
      rw [this]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      show (b k0).ofLp ∈ eigSpace H (eigE H 1)
      rw [eigSpace, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      have := congrArg WithLp.ofLp (hev k0)
      rw [Matrix.ofLp_toEuclideanLin_apply, WithLp.ofLp_smul] at this
      rw [this, hE1]
  rw [hspan, finrank_span_singleton hv0]

end W18T1

open SFHeisGap W18T1 in
/-- **Theorem 1** (arXiv:2607.14401v1, Theorem 1, p. 2). -/
theorem solution {n : ℕ} (hn : 1 ≤ n) (D : HeisData n) (hD : D.IsSF) :
    2 * (⨅ i : Fin n, D.μz i) ≤ eigE D.ham 2 - eigE D.ham 1 ∧
      ((∀ i, 0 < D.μz i) → Module.finrank ℂ (eigSpace D.ham (eigE D.ham 1)) = 1) := by
  have hH : D.ham.IsHermitian := ham_herm D
  have hN : 2 ≤ Fintype.card (Fin n → Fin 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := D.μz)
  have hle : ∀ i, (⨅ i : Fin n, D.μz i) ≤ D.μz i := fun i => ciInf_le (Set.finite_range _).bddBelow i
  have hμ0 : 0 ≤ ⨅ i : Fin n, D.μz i := by rw [← hi0]; exact hD.2 i0
  have hE1 : eigE D.ham 1 = hH.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - 0, by omega⟩ :=
    eigE_eq D.ham hH 0 (by omega)
  have hE2 : eigE D.ham 2 = hH.eigenvalues₀ ⟨Fintype.card (Fin n → Fin 2) - 1 - 1, by omega⟩ :=
    eigE_eq D.ham hH 1 (by omega)
  have hmono : eigE D.ham 1 ≤ eigE D.ham 2 := by
    rw [hE1, hE2]
    apply hH.eigenvalues₀_antitone
    rw [Fin.mk_le_mk]
    omega
  have gap : 2 * (⨅ i : Fin n, D.μz i) ≤ eigE D.ham 2 - eigE D.ham 1 := by
    rcases eq_or_lt_of_le hμ0 with h0 | hpos
    · rw [← h0]; linarith
    · set μ := ⨅ i : Fin n, D.μz i with hμdef
      let D' : HeisData n := { D with μz := fun i => D.μz i - μ }
      have hD' : D'.IsSF := ⟨hD.1, fun i => by
        show 0 ≤ D.μz i - μ
        linarith [hle i]⟩
      have hedges : D'.edges = D.edges := rfl
      have hbt : ∀ i j, D'.bondTerm i j = D.bondTerm i j := fun _ _ => rfl
      have hham : D'.ham = D.ham + (μ : ℂ) • sumZ n := by
        unfold HeisData.ham sumZ
        have e : ∀ i : Fin n, ((D'.μx i : ℂ) • onQubit i pauliX + (D'.μy i : ℂ) • onQubit i pauliY +
            (D'.μz i : ℂ) • onQubit i pauliZ) =
            ((D.μx i : ℂ) • onQubit i pauliX + (D.μy i : ℂ) • onQubit i pauliY +
              (D.μz i : ℂ) • onQubit i pauliZ) - (μ : ℂ) • onQubit i pauliZ := by
          intro i
          show ((D.μx i : ℂ) • onQubit i pauliX + (D.μy i : ℂ) • onQubit i pauliY +
            (((D.μz i - μ) : ℝ) : ℂ) • onQubit i pauliZ) = _
          push_cast
          rw [sub_smul]
          abel
        rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, Finset.smul_sum, hedges]
        simp only [hbt]
        abel
      have hLY : ∀ β ∈ Set.Icc (0 : ℝ) 1,
          IsLY 1 (flatten (NormedSpace.exp (-(β : ℂ) • (D.ham + (μ : ℂ) • sumZ n)))) := by
        intro β hβ
        have h3 := SFHeisGap.fact_3 D' hD' β hβ.1
        rw [hham] at h3
        unfold gibbs at h3
        set c := Matrix.trace (NormedSpace.exp (-(β : ℂ) • (D.ham + (μ : ℂ) • sumZ n))) with hc
        have hc0 : c ≠ 0 := by
          intro h0
          rw [h0, _root_.inv_zero, zero_smul] at h3
          apply h3 (fun _ => 0) (fun _ => by norm_num)
          unfold genPoly flatten
          simp
        intro v hv
        have h4 := h3 v hv
        intro h5
        apply h4
        have : genPoly (flatten (c⁻¹ • NormedSpace.exp (-(β : ℂ) • (D.ham + (μ : ℂ) • sumZ n)))) v =
            c⁻¹ * genPoly (flatten (NormedSpace.exp (-(β : ℂ) • (D.ham + (μ : ℂ) • sumZ n)))) v := by
          unfold genPoly flatten
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro w _
          simp [Matrix.smul_apply, mul_assoc]
        rw [this, h5, mul_zero]
      exact (SFHeisGap.theorem_1_remark hn D.ham hH μ hpos 1 one_pos hLY).2.2
  refine ⟨gap, fun hpos => ?_⟩
  have hμpos : 0 < ⨅ i : Fin n, D.μz i := by rw [← hi0]; exact hpos i0
  exact nondeg D.ham hH hN (by linarith)
