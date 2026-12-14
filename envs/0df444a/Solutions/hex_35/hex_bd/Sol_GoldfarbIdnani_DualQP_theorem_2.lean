-- Prove2me | solution 1 for GoldfarbIdnani.DualQP.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:04:36.322497+00:00
-- url     : https://prove2.me/submissions/dce0d0f9-ccd6-4a3b-ae3f-2d51fdf8e337

import Mathlib
import Definitions.hex_fc.hex_87.Def_GoldfarbIdnani_DualQP_QP
set_option autoImplicit false
namespace GoldfarbIdnani.DualQP

open Matrix

lemma pd_nonneg {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ (G *ᵥ x) := by
  by_cases hx : x = 0
  · simp [hx]
  · simpa using (hG.dotProduct_mulVec_pos hx).le

lemma pd_eq_zero {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x : Fin n → ℝ)
    (h : x ⬝ᵥ (G *ᵥ x) ≤ 0) : x = 0 := by
  by_contra hx
  have := hG.dotProduct_mulVec_pos hx
  simp at this
  linarith

lemma Nmat_mulVec {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (v : A → ℝ) :
    Nmat C A *ᵥ v = ∑ j, v j • normal C j := by
  ext k
  simp [mulVec, dotProduct, Nmat, normal, Finset.sum_apply, mul_comm]

lemma Nmat_inj {n m : ℕ} {C : Matrix (Fin n) (Fin m) ℝ} {A : Finset (Fin m)} (hA : LinIndep C A) :
    Function.Injective (Nmat C A).mulVec := by
  intro v w h
  have h' : Nmat C A *ᵥ v = Nmat C A *ᵥ w := h
  have h1 : Nmat C A *ᵥ (v - w) = 0 := by rw [mulVec_sub, h']; simp
  rw [Nmat_mulVec] at h1
  have := Fintype.linearIndependent_iff.mp hA (v - w) h1
  funext i
  have := this i
  simpa [sub_eq_zero] using this

lemma M_posdef {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) :
    ((Nmat C A)ᵀ * G⁻¹ * Nmat C A).PosDef := by
  have := hG.inv.conjTranspose_mul_mul_same (Nmat_inj hA)
  simpa [conjTranspose_eq_transpose_of_trivial] using this

lemma H_eq {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ)
    (A : Finset (Fin m)) (g : Fin n → ℝ) :
    Hmat G C A *ᵥ g = G⁻¹ *ᵥ (g - Nmat C A *ᵥ (Nstar G C A *ᵥ g)) := by
  simp only [Hmat, Nstar, Matrix.sub_mulVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]

lemma NtH {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) (g : Fin n → ℝ) :
    (Nmat C A)ᵀ *ᵥ (Hmat G C A *ᵥ g) = 0 := by
  have hMu : IsUnit ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) := (M_posdef hG hA).isUnit
  have hMM : ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) * ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
  have key : (Nmat C A)ᵀ * G⁻¹ * Nmat C A * Nstar G C A = (Nmat C A)ᵀ * G⁻¹ := by
    simp only [Nstar]
    calc _ = ((Nmat C A)ᵀ * G⁻¹ * Nmat C A * ((Nmat C A)ᵀ * G⁻¹ * Nmat C A)⁻¹) *
          ((Nmat C A)ᵀ * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hMM, Matrix.one_mul]
  rw [H_eq, mulVec_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, key]
  simp

lemma GH {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (C : Matrix (Fin n) (Fin m) ℝ)
    (A : Finset (Fin m)) (g : Fin n → ℝ) :
    G *ᵥ (Hmat G C A *ᵥ g) = g - Nmat C A *ᵥ (Nstar G C A *ᵥ g) := by
  rw [H_eq, mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit)]
  simp

lemma sym_dot {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (x y : Fin n → ℝ) :
    x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  have hGT : Gᵀ = G := by
    have := hG.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec]
  conv_lhs => rw [← hGT, vecMul_transpose]
  rw [dotProduct_comm]

lemma f_add {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (a x d : Fin n → ℝ) :
    f a G (x + d) = f a G x + grad a G x ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ (G *ᵥ d)) := by
  have := sym_dot hG x d
  simp only [f, grad, dotProduct_add, add_dotProduct, mulVec_add]
  linarith [this, dotProduct_comm (G *ᵥ x) d]

lemma slack_add {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ) (x d : Fin n → ℝ)
    (i : Fin m) : slack C b (x + d) i = slack C b x i + normal C i ⬝ᵥ d := by
  simp [slack, dotProduct_add]; ring

lemma normal_dot {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (i : A)
    (d : Fin n → ℝ) : normal C i ⬝ᵥ d = ((Nmat C A)ᵀ *ᵥ d) i := rfl

lemma Nu_dot {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (A : Finset (Fin m)) (u : A → ℝ)
    (d : Fin n → ℝ) : (Nmat C A *ᵥ u) ⬝ᵥ d = u ⬝ᵥ ((Nmat C A)ᵀ *ᵥ d) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

theorem opt_iff {n m : ℕ} (a : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (A : Finset (Fin m)) (xbar : Fin n → ℝ)
    (hG : G.PosDef) (hA : LinIndep C A) (hM : ∀ i ∈ A, slack C b xbar i = 0) :
    IsOptimalFor a G C b A xbar ↔
      ((∀ i ∈ A, 0 ≤ multVec G C A (grad a G xbar) i) ∧
        Hmat G C A *ᵥ grad a G xbar = 0) := by
  generalize hg : grad a G xbar = g
  set u := Nstar G C A *ᵥ g with hu
  have hfeas0 : FeasibleFor C b A xbar := fun i hi => by rw [hM i hi]
  have hgN : Hmat G C A *ᵥ g = 0 → g = Nmat C A *ᵥ u := by
    intro h
    have := GH hG C A g
    rw [h, mulVec_zero] at this
    exact (sub_eq_zero.mp this.symm)
  have hmv : ∀ i (hi : i ∈ A), multVec G C A g i = u ⟨i, hi⟩ := by
    intro i hi; simp [multVec, hi, hu]
  constructor
  · rintro ⟨-, hopt⟩
    set w := Hmat G C A *ᵥ g with hw
    have hNw : (Nmat C A)ᵀ *ᵥ w = 0 := NtH hG hA g
    have hGw : G *ᵥ w = g - Nmat C A *ᵥ u := GH hG C A g
    have hgw : g ⬝ᵥ w = w ⬝ᵥ (G *ᵥ w) := by
      rw [hGw, dotProduct_sub, dotProduct_comm w (Nmat C A *ᵥ u), Nu_dot, hNw]
      simp [dotProduct_comm]
    have hw0 : w = 0 := by
      have hf : FeasibleFor C b A (xbar + -w) := by
        intro i hi
        rw [slack_add, hM i hi, normal_dot C A ⟨i, hi⟩, mulVec_neg, hNw]
        simp
      have h1 := hopt _ hf
      rw [f_add hG, hg, dotProduct_neg] at h1
      have h2 : (-w) ⬝ᵥ (G *ᵥ (-w)) = w ⬝ᵥ (G *ᵥ w) := by
        simp [mulVec_neg]
      rw [h2, hgw] at h1
      exact pd_eq_zero hG w (by linarith)
    refine ⟨?_, hw0⟩
    intro i hi
    by_contra hneg
    rw [hmv i hi] at hneg
    replace hneg := not_le.mp hneg
    set i0 : A := ⟨i, hi⟩
    have hg2 := hgN hw0
    obtain ⟨M, hMdef⟩ : ∃ M, M = (Nmat C A)ᵀ * G⁻¹ * Nmat C A := ⟨_, rfl⟩
    have hMu : IsUnit M := by rw [hMdef]; exact (M_posdef hG hA).isUnit
    have hMM : M * M⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
    set e : A → ℝ := Pi.single i0 1 with he
    set d : Fin n → ℝ := G⁻¹ *ᵥ (Nmat C A *ᵥ (M⁻¹ *ᵥ e)) with hd
    have hNd : (Nmat C A)ᵀ *ᵥ d = e := by
      have : (Nmat C A)ᵀ *ᵥ d = (M * M⁻¹) *ᵥ e := by
        rw [hd]; simp only [mulVec_mulVec, hMdef, Matrix.mul_assoc]
      rw [this, hMM, one_mulVec]
    set c := d ⬝ᵥ (G *ᵥ d) with hc
    have hc0 : 0 ≤ c := pd_nonneg hG d
    have hgd : g ⬝ᵥ d = u i0 := by
      rw [hg2, Nu_dot, hNd, he]
      simp
    set t : ℝ := -(u i0) / (c + 1) with ht
    have htpos : 0 < t := by
      rw [ht]; apply div_pos <;> linarith
    have htc : t * (c + 1) = -(u i0) := by
      rw [ht]; field_simp
    have hf : FeasibleFor C b A (xbar + t • d) := by
      intro j hj
      rw [slack_add, hM j hj, normal_dot C A ⟨j, hj⟩, mulVec_smul, hNd]
      simp only [Pi.smul_apply, smul_eq_mul, zero_add, he, Pi.single_apply]
      split_ifs <;> simp [htpos.le]
    have h1 := hopt _ hf
    rw [f_add hG, hg] at h1
    simp only [smul_dotProduct, dotProduct_smul, mulVec_smul, smul_eq_mul, hgd] at h1
    rw [← hc] at h1
    have : t * t * c = t * (-(u i0) - t) := by nlinarith [htc]
    nlinarith [this]
  · rintro ⟨hu0, hH⟩
    refine ⟨hfeas0, fun y hy => ?_⟩
    have hg2 := hgN hH
    have hyx : y = xbar + (y - xbar) := by abel
    rw [hyx, f_add hG, hg]
    have h1 : 0 ≤ g ⬝ᵥ (y - xbar) := by
      rw [hg2, Nu_dot, dotProduct]
      apply Finset.sum_nonneg
      intro i _
      apply mul_nonneg
      · rw [← hmv i.1 i.2]; exact hu0 i.1 i.2
      · rw [← normal_dot C A i]
        have := hy i.1 i.2
        have h3 := slack_add C b xbar (y - xbar) i.1
        rw [← hyx, hM i.1 i.2, zero_add] at h3
        linarith
    have h2 := pd_nonneg hG (y - xbar)
    linarith


lemma Nstar_N {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) :
    Nstar G C A * Nmat C A = 1 := by
  have hMu : IsUnit ((Nmat C A)ᵀ * G⁻¹ * Nmat C A) := (M_posdef hG hA).isUnit
  have := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMu)
  simpa only [Nstar, Matrix.mul_assoc] using this

lemma H_N {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin n) (Fin m) ℝ}
    {A : Finset (Fin m)} (hG : G.PosDef) (hA : LinIndep C A) (v : A → ℝ) :
    Hmat G C A *ᵥ (Nmat C A *ᵥ v) = 0 := by
  have h : Nstar G C A *ᵥ (Nmat C A *ᵥ v) = v := by
    rw [mulVec_mulVec, Nstar_N hG hA, one_mulVec]
  rw [H_eq, h, sub_self, mulVec_zero]


lemma linIndep_iff {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin m)) :
    LinIndep C S ↔ ∀ c : Fin m → ℝ, ∑ i ∈ S, c i • normal C i = 0 → ∀ i ∈ S, c i = 0 := by
  unfold LinIndep
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc i hi
    have := h (fun j => c j) (by
      rw [← hc]; exact Finset.sum_coe_sort S (fun i => c i • normal C i)) ⟨i, hi⟩
    exact this
  · intro h c hc i
    classical
    let c' : Fin m → ℝ := fun j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
    have := h c' (by
      rw [← Finset.sum_coe_sort S (fun i => c' i • normal C i)]
      rw [← hc]
      apply Finset.sum_congr rfl
      intro j _
      simp [c', j.2]) i i.2
    simpa [c', i.2] using this

lemma sum_form {n m : ℕ} (C : Matrix (Fin n) (Fin m) ℝ) (S : Finset (Fin m)) (v : Fin m → ℝ) :
    Nmat C S *ᵥ (fun j : S => v j) = ∑ i ∈ S, v i • normal C i := by
  rw [Nmat_mulVec]
  exact Finset.sum_coe_sort S (fun i => v i • normal C i)

theorem main {n m : ℕ} (a : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (A : Finset (Fin m)) (p : Fin m) (r : Fin m → ℝ)
    (hG : G.PosDef) (hS : IsSPair a G C b x A) (hpA : p ∉ A)
    (hr_supp : ∀ i, i ∉ A → r i = 0)
    (hnp : normal C p = ∑ i ∈ A, r i • normal C i)
    (hp : slack C b x p < 0) :
    ((∀ j ∈ A, r j ≤ 0) → ¬ ∃ y, FeasibleFor C b (insert p A) y) ∧
    (∀ k ∈ A, 0 < r k →
      (∀ j ∈ A, 0 < r j →
        multVec G C A (grad a G x) k / r k ≤ multVec G C A (grad a G x) j / r j) →
      IsVTriple a G C b x (A.erase k) p) := by
  classical
  obtain ⟨hLI, hact, hopt⟩ := hS
  constructor
  · rintro hr ⟨y, hy⟩
    have hyp : 0 ≤ slack C b y p := hy p (Finset.mem_insert_self _ _)
    have h1 : normal C p ⬝ᵥ y = ∑ i ∈ A, r i * (normal C i ⬝ᵥ y) := by
      rw [hnp, sum_dotProduct]
      simp [smul_dotProduct]
    have h2 : normal C p ⬝ᵥ x = ∑ i ∈ A, r i * b i := by
      rw [hnp, sum_dotProduct]
      apply Finset.sum_congr rfl
      intro i hi
      have := hact i hi
      simp only [slack] at this
      rw [smul_dotProduct, smul_eq_mul]
      rw [sub_eq_zero.mp this]
    have h3 : ∑ i ∈ A, r i * (normal C i ⬝ᵥ y) ≤ ∑ i ∈ A, r i * b i := by
      apply Finset.sum_le_sum
      intro i hi
      have := hy i (Finset.mem_insert_of_mem hi)
      simp only [slack] at this
      exact mul_le_mul_of_nonpos_left (by linarith) (hr i hi)
    simp only [slack] at hyp hp
    linarith
  · intro k hk hrk hmin
    have hopt' := (opt_iff a G C b A x hG hLI hact).mp hopt
    obtain ⟨hu0, hH⟩ := hopt'
    set g := grad a G x with hg
    set U := multVec G C A g with hU
    have hGH := GH hG C A g
    rw [hH, mulVec_zero] at hGH
    have hgN : g = Nmat C A *ᵥ (Nstar G C A *ᵥ g) := (sub_eq_zero.mp hGH.symm)
    have hgsum : g = ∑ i ∈ A, U i • normal C i := by
      rw [hgN]
      have := sum_form C A U
      rw [← this]
      congr 1
      funext j
      simp [hU, multVec, j.2]
    set θ := U k / r k with hθ
    have hθk : θ * r k = U k := by rw [hθ]; field_simp
    have hθ0 : 0 ≤ θ := div_nonneg (hu0 k hk) hrk.le
    set A' := A.erase k with hA'
    have hpA' : p ∉ A' := fun h => hpA (Finset.mem_of_mem_erase h)
    let V : Fin m → ℝ := fun j => if j = p then θ else U j - θ * r j
    have hsumV : ∑ j ∈ insert p A', V j • normal C j = g := by
      rw [Finset.sum_insert hpA']
      have e1 : ∑ j ∈ A', V j • normal C j = ∑ j ∈ A', (U j • normal C j - θ • (r j • normal C j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        have : j ≠ p := fun h => hpA' (h ▸ hj)
        simp [V, this, sub_smul, mul_smul]
      rw [e1, Finset.sum_sub_distrib, ← Finset.smul_sum]
      have hs1 := Finset.add_sum_erase A (fun j => U j • normal C j) hk
      have hs2 := Finset.add_sum_erase A (fun j => r j • normal C j) hk
      simp only [V, if_true]
      have hnp' : normal C p = r k • normal C k + ∑ j ∈ A', r j • normal C j := by
        rw [hnp, ← hs2]
      rw [hgsum, ← hs1, hnp', smul_add, smul_smul, hθk]
      abel
    have hLI' : LinIndep C (insert p A') := by
      rw [linIndep_iff] at hLI ⊢
      intro c hc i hi
      rw [Finset.sum_insert hpA'] at hc
      let d : Fin m → ℝ := fun j => (if j = k then 0 else c j) + c p * r j
      have hd : ∑ j ∈ A, d j • normal C j = 0 := by
        have e : ∑ j ∈ A, d j • normal C j = ∑ j ∈ A, (if j = k then 0 else c j) • normal C j
            + c p • ∑ j ∈ A, r j • normal C j := by
          rw [Finset.smul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          simp only [d, add_smul, mul_smul]
        have e2 : ∑ j ∈ A, (if j = k then 0 else c j) • normal C j = ∑ j ∈ A', c j • normal C j := by
          rw [← Finset.sum_erase A (f := fun j => (if j = k then 0 else c j) • normal C j) (a := k) (by simp)]
          apply Finset.sum_congr rfl
          intro j hj
          simp [Finset.ne_of_mem_erase hj]
        rw [e, e2, ← hnp, add_comm]
        exact hc
      have hdk := hLI d hd k hk
      have hcp : c p = 0 := by
        simp only [d, if_true, zero_add] at hdk
        rcases mul_eq_zero.mp hdk with h | h
        · exact h
        · exact absurd h hrk.ne'
      have hdj : ∀ j ∈ A', c j = 0 := by
        intro j hj
        have := hLI d hd j (Finset.mem_of_mem_erase hj)
        simp only [d, Finset.ne_of_mem_erase hj, if_false, hcp] at this
        simpa using this
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h]; exact hcp
      · exact hdj i h
    refine ⟨hpA', hLI', hp, fun i hi => hact i (Finset.mem_of_mem_erase hi), ?_, ?_⟩
    · have hw : g = Nmat C (insert p A') *ᵥ (fun j : (insert p A' : Finset (Fin m)) => V j) := by
        rw [sum_form, hsumV]
      have := H_N hG hLI' (fun j : (insert p A' : Finset (Fin m)) => V j)
      rw [← hw] at this
      exact this
    · intro i hi
      have hw : g = Nmat C (insert p A') *ᵥ (fun j : (insert p A' : Finset (Fin m)) => V j) := by
        rw [sum_form, hsumV]
      have hN : Nstar G C (insert p A') *ᵥ g = (fun j : (insert p A' : Finset (Fin m)) => V j) := by
        rw [hw, mulVec_mulVec, Nstar_N hG hLI', one_mulVec]
      rw [← hg]
      simp only [multVec, dif_pos hi, hN]
      by_cases hip : i = p
      · simp [V, hip, hθ0]
      · have hiA' : i ∈ A' := by simpa [hip] using hi
        have hiA : i ∈ A := Finset.mem_of_mem_erase hiA'
        simp only [V, hip, if_false]
        by_cases hri : r i ≤ 0
        · have := hu0 i hiA
          nlinarith [mul_nonneg hθ0 (neg_nonneg.mpr hri)]
        · push_neg at hri
          have := hmin i hiA hri
          rw [le_div_iff₀ hri] at this
          linarith

end GoldfarbIdnani.DualQP

open Matrix
theorem solution {n m : ℕ} (a : Fin n → ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin m) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) (A : Finset (Fin m)) (p : Fin m) (r : Fin m → ℝ)
    (hG : G.PosDef) (hS : GoldfarbIdnani.DualQP.IsSPair a G C b x A) (hpA : p ∉ A)
    (hr_supp : ∀ i, i ∉ A → r i = 0)
    (hnp : GoldfarbIdnani.DualQP.normal C p = ∑ i ∈ A, r i • GoldfarbIdnani.DualQP.normal C i)
    (hp : GoldfarbIdnani.DualQP.slack C b x p < 0) :
    ((∀ j ∈ A, r j ≤ 0) → ¬ ∃ y, GoldfarbIdnani.DualQP.FeasibleFor C b (insert p A) y) ∧
    (∀ k ∈ A, 0 < r k →
      (∀ j ∈ A, 0 < r j →
        GoldfarbIdnani.DualQP.multVec G C A (GoldfarbIdnani.DualQP.grad a G x) k / r k ≤
          GoldfarbIdnani.DualQP.multVec G C A (GoldfarbIdnani.DualQP.grad a G x) j / r j) →
      GoldfarbIdnani.DualQP.IsVTriple a G C b x (A.erase k) p) :=
  GoldfarbIdnani.DualQP.main a G C b x A p r hG hS hpA hr_supp hnp hp
