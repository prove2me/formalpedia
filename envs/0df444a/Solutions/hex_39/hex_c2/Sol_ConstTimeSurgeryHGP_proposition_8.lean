-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:22:41.466721+00:00
-- url     : https://prove2.me/submissions/a11b26a5-3c41-4f18-96b1-fd3a2fb8c6a1

import Definitions.hex_7c.hex_36.Def_ConstTimeSurgeryHGP_Toric

open ConstTimeSurgeryHGP
open scoped Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Prop8Aux

open BasedComplex

/-- Over a field, a vector orthogonal to `ker A` lies in the range of `Aᵀ`. -/
lemma mem_range_transpose {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n (ZMod 2)) (v : n → ZMod 2) (hv : ∀ w, A.mulVec w = 0 → v ⬝ᵥ w = 0) :
    ∃ u : m → ZMod 2, v = A.transpose.mulVec u := by
  have hmem : dotProductEquiv (ZMod 2) n v ∈
      (LinearMap.ker (Matrix.mulVecLin A)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    simp [hv w hw]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨(dotProductEquiv (ZMod 2) m).symm ψ, ?_⟩
  set u := (dotProductEquiv (ZMod 2) m).symm ψ with hu
  have hψu : ψ = dotProductEquiv (ZMod 2) m u := by rw [hu, LinearEquiv.apply_symm_apply]
  have key : ∀ w, u ⬝ᵥ A.mulVec w = v ⬝ᵥ w := by
    intro w
    have := congrArg (fun φ : Module.Dual (ZMod 2) (n → ZMod 2) => φ w) hψ
    simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, hψu] at this
    simpa using this
  funext j
  have := key (Pi.single j 1)
  rw [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  rw [Matrix.mulVec_transpose]
  exact this.symm

lemma kron_bd_apply {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (u u' : α) (v v' : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B) (u, v) (u', v') =
      A u u' * (if v = v' then 1 else 0) + (if u = u' then 1 else 0) * B v v' := by
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma kron_bdT_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).transpose.mulVec x (u, v) =
      A.transpose.mulVec (fun u' => x (u', v)) u + B.transpose.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [hu']
    · simp

lemma kron_bd_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).mulVec x (u, v) =
      A.mulVec (fun u' => x (u', v)) u + B.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [Ne.symm hu']
    · simp

/-- The coboundary of the tensor product acts factorwise. -/
lemma sum_tensor' {G D : BasedComplex} {M : Type} [AddCommMonoid M] (f : (tensor G D).Cell → M) :
    ∑ p, f p = ∑ u : G.Cell, ∑ v : D.Cell, f (u, v) :=
  Fintype.sum_prod_type f

lemma tensor_bdT_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.transpose.mulVec x (u, v) =
      G.bd.transpose.mulVec (fun u' => x (u', v)) u +
        D.bd.transpose.mulVec (fun v' => x (u, v')) v :=
  kron_bdT_mulVec G.bd D.bd x u v

/-- The boundary of the tensor product acts factorwise. -/
lemma tensor_bd_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.mulVec x (u, v) =
      G.bd.mulVec (fun u' => x (u', v)) u + D.bd.mulVec (fun v' => x (u, v')) v :=
  kron_bd_mulVec G.bd D.bd x u v

lemma wt_eq_sum {X : Type} [Fintype X] (x : X → ZMod 2) :
    wt x = ∑ a, if x a ≠ 0 then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

lemma zmod2_add_eq_zero' (a : ZMod 2) (h : a + 1 = 0) : a = 1 := by
  revert a h; decide

lemma zmod2_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

lemma two_add_self {X : Type} (u : X → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

/-- A chain orthogonal to all cycles of its degree is a coboundary of a chain one degree lower. -/
lemma exists_coboundary (G : BasedComplex) (k : ℤ) (z : G.Cell → ZMod 2) (hz : G.IsChain k z)
    (horth : ∀ w, G.IsChain k w → G.bd.mulVec w = 0 → z ⬝ᵥ w = 0) :
    ∃ α, G.IsChain (k - 1) α ∧ z = G.bd.transpose.mulVec α := by
  classical
  obtain ⟨u, hu⟩ := mem_range_transpose G.bd z (by
    intro w hw
    let wk : G.Cell → ZMod 2 := fun e => if G.deg e = k then w e else 0
    have hwk : G.IsChain k wk := by
      intro e he
      by_contra h
      exact he (if_neg h)
    have hbwk : G.bd.mulVec wk = 0 := by
      funext e'
      have h0 := congrFun hw e'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      by_cases he' : G.deg e' + 1 = k
      · rw [← h0]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_pos (by omega : G.deg e = k)]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_neg (by omega : ¬ G.deg e = k), mul_zero]
    have hzw : z ⬝ᵥ w = z ⬝ᵥ wk := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : G.deg e = k
      · simp [wk, he]
      · have : z e = 0 := by by_contra h; exact he (hz e h)
        simp [this]
    rw [hzw]
    exact horth wk hwk hbwk)
  let α : G.Cell → ZMod 2 := fun e => if G.deg e = k - 1 then u e else 0
  refine ⟨α, ?_, ?_⟩
  · intro e he
    by_contra h
    exact he (if_neg h)
  · funext e
    rw [hu]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    by_cases he : G.deg e = k
    · refine Finset.sum_congr rfl fun e' _ => ?_
      by_cases hbe : G.bd e' e = 0
      · simp [hbe]
      · have := G.bd_deg e' e hbe
        simp only [α, if_pos (by omega : G.deg e' = k - 1)]
    · have h1 : (∑ e', G.bd e' e * α e') = 0 := by
        refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [α, if_neg (by omega : ¬ G.deg e' = k - 1), mul_zero]
      rw [h1]
      have hze : z e = 0 := by by_contra h; exact he (hz e h)
      rw [← hze, hu]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma zmod2_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma coboundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain k y) :
    X.IsChain (k + 1) (X.bd.transpose.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e' e ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e' e h1
  rw [hy e' h2] at this
  omega

lemma bdT_bdT (X : BasedComplex) (y : X.Cell → ZMod 2) :
    X.bd.transpose.mulVec (X.bd.transpose.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, X.bd_sq, Matrix.transpose_zero,
    Matrix.zero_mulVec]

lemma cone_bdT_mulVec {A C : BasedComplex} (f : ChainMap A C) (α : A.Cell → ZMod 2)
    (β : C.Cell → ZMod 2) :
    (cone f).bd.transpose.mulVec (Sum.elim α β : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.transpose.mulVec α + f.mat.transpose.mulVec β) (C.bd.transpose.mulVec β) :
        (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).transpose.mulVec (Sum.elim α β) = _
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.transpose_zero, Matrix.zero_mulVec, zero_add]

lemma kron_one_transpose_mulVec {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] (A : Matrix γ α (ZMod 2)) (x : γ × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2))).transpose.mulVec x (u, v) =
      A.transpose.mulVec (fun q => x (q, v)) u := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma tensorId_matT_mulVec {A C D : BasedComplex} (f : ChainMap A C)
    (x : (tensor C D).Cell → ZMod 2) (u : A.Cell) (v : D.Cell) :
    (f.tensorId D).mat.transpose.mulVec x (u, v) = f.mat.transpose.mulVec (fun q => x (q, v)) u :=
  kron_one_transpose_mulVec f.mat x u v

/-- The column sums of the cyclic repetition check matrix vanish. -/
lemma cycMat_col_sum {d : ℕ} (j : Fin d) : ∑ k, cycMat d k j = 0 := by
  simp only [cycMat, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact CharTwo.add_self_eq_zero 1

/-- The row sums of the cyclic repetition check matrix vanish. -/
lemma cycMat_row_sum {d : ℕ} (k : Fin d) : ∑ j, cycMat d k j = 0 := by
  simp only [cycMat, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have : (∑ j : Fin d, if k = finRotate d j then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single ((finRotate d).symm k)]
    · rw [Equiv.apply_symm_apply, if_pos rfl]
    · intro j _ hj
      rw [if_neg]
      intro hk
      apply hj
      rw [hk, Equiv.symm_apply_apply]
    · simp
  rw [this]
  exact CharTwo.add_self_eq_zero 1

lemma toric_bd_apply {M d : ℕ} (p q : (toricCopies M d).Cell) :
    (toricCopies M d).bd p q =
      Matrix.fromBlocks 0 0 ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d) 0 p q := rfl

lemma cyc_bd_apply {d : ℕ} (p q : (cycComplex d).Cell) :
    (cycComplex d).bd p q = Matrix.fromBlocks 0 0 (cycMat d) 0 p q := rfl

lemma mulVec_mul_const {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) : A.mulVec (fun i => x i * c) = fun k => A.mulVec x k * c := by
  funext k; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma mulVec_const_mul {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) : A.mulVec (fun i => c * x i) = fun k => c * A.mulVec x k := by
  funext k; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_cone' {A C : BasedComplex} (f : ChainMap A C) {N : Type} [AddCommMonoid N]
    (F : (cone f).Cell → N) :
    ∑ p, F p = ∑ x : A.Cell, F (Sum.inl x) + ∑ x : C.Cell, F (Sum.inr x) :=
  Fintype.sum_sum_type F

lemma sum_toric' {M d : ℕ} {N : Type} [AddCommMonoid N] (F : (toricCopies M d).Cell → N) :
    ∑ p, F p = ∑ x : Fin M × Fin d, F (Sum.inl x) + ∑ x : Fin M × Fin d, F (Sum.inr x) :=
  Fintype.sum_sum_type F

lemma sum_cyc' {d : ℕ} {N : Type} [AddCommMonoid N] (F : (cycComplex d).Cell → N) :
    ∑ p, F p = ∑ x : Fin d, F (Sum.inl x) + ∑ x : Fin d, F (Sum.inr x) :=
  Fintype.sum_sum_type F

/-- The all-ones check vector of copy `m` is a cocycle of `C′•` (standard form). -/
lemma toric_onesT {M d : ℕ} (m : Fin M) :
    (Matrix.fromBlocks (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim 0 (fun p : Fin M × Fin d => if p.1 = m then 1 else 0)) = 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hH : ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d).transpose.mulVec
      (fun p : Fin M × Fin d => if p.1 = m then 1 else 0) = 0 := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single q.1]
    · by_cases hq : q.1 = m
      · simp only [if_pos rfl, if_pos hq]
        exact cycMat_col_sum q.2
      · simp [hq]
    · intro m' _ hm'
      simp [hm']
    · simp
  rw [hH]
  exact Sum.elim_zero_zero

/-- A bit of the cyclic repetition complex is a cocycle (standard form). -/
lemma cyc_bitT {d : ℕ} (j : Fin d) :
    (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (cycMat d) (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (fun v : Fin d ⊕ Fin d => if v = Sum.inl j then 1 else 0) = 0 := by
  have e : (fun v : Fin d ⊕ Fin d => if v = Sum.inl j then (1 : ZMod 2) else 0) =
      Sum.elim (fun i => if i = j then 1 else 0) 0 := by
    funext v; cases v <;> simp
  rw [e, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

lemma cyc_bitT' {d : ℕ} (j : Fin d) :
    (cycComplex d).bd.transpose.mulVec
      (Sum.elim (fun i => if i = j then 1 else 0) 0 : Fin d ⊕ Fin d → ZMod 2) = 0 := by
  show (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (cycMat d)
      (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim (fun i => if i = j then 1 else 0) 0) = 0
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

end Prop8Aux

open Prop8Aux in
/-- Proposition 8 (arXiv:2603.02157v1, p. 27): in the toric setting of Appendix B (`M` toric
codes of distance `d`, a gadget `g : G• → C′•` measuring `((b ⊗ 1_d) ⊗ e_l, 0)` with gadget
conditions 2-4 and (B15)), every degree-1 chain of `cone(f) = cone(g ⊗ id_D)` homologous to
`Z̄^{h,cone}_m = (0, 0, 0, (e_m ⊗ e_h) ⊗ 1_{D_1})` has Hamming weight at least `d`. -/
theorem solution {M d : ℕ} (b : Fin M → ZMod 2) {G : BasedComplex}
    (g : ChainMap G (toricCopies M d)) (w : ℕ) (hg : IsToricGadget g b w)
    (hB15 : CondB15 g (orthSubspace fun _ : Fin 1 => b)) (m : Fin M) (h : Fin d)
    (z : (cone (g.tensorId (cycComplex d))).Cell → ZMod 2)
    (hz : (cone (g.tensorId (cycComplex d))).IsBoundary 1
      (z + inclVec (g.tensorId (cycComplex d))
        (tensorVec (checkVec (Pi.single (m, h) 1)) (repBitVec fun _ => 1)))) :
    d ≤ wt z := by
  classical
  obtain ⟨_, ⟨hH0, _⟩, _, _⟩ := hg
  -- the all-ones check vector of copy `m`, a cocycle of `C′•`
  let one_m : (toricCopies M d).Cell → ZMod 2 := Sum.elim 0 (fun p => if p.1 = m then 1 else 0)
  have hC'one : (toricCopies M d).bd.transpose.mulVec one_m = 0 := toric_onesT m
  have hone_deg : ∀ q, one_m q ≠ 0 → (toricCopies M d).deg q = 0 := by
    rintro (q | q) hq
    · exact absurd rfl hq
    · rfl
  -- `g_0ᵀ 1_m` is a coboundary of `G•`
  obtain ⟨γ, hγ⟩ := mem_range_transpose G.bd (g.mat.transpose.mulVec one_m) (by
    intro w hw
    let w0 : G.Cell → ZMod 2 := fun e => if G.deg e = 0 then w e else 0
    have hw0ch : G.IsChain 0 w0 := by
      intro e he; by_contra hc; exact he (if_neg hc)
    have hbw0 : G.bd.mulVec w0 = 0 := by
      funext e'
      have h0 := congrFun hw e'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      by_cases he' : G.deg e' + 1 = 0
      · rw [← h0]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [w0, if_pos (by omega : G.deg e = 0)]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [w0, if_neg (by omega : ¬ G.deg e = 0), mul_zero]
    obtain ⟨s, _, hws⟩ := hH0 w0 ⟨hw0ch, hbw0⟩
    have h1 : (g.mat.transpose.mulVec one_m) ⬝ᵥ w = one_m ⬝ᵥ g.mat.mulVec w := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have h2 : one_m ⬝ᵥ g.mat.mulVec w = one_m ⬝ᵥ g.mat.mulVec w0 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : one_m q = 0
      · rw [hq, zero_mul, zero_mul]
      · congr 1
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hgu : g.mat q u = 0
        · simp [hgu]
        · have h3 := g.mat_deg q u hgu
          rw [hone_deg q hq] at h3
          simp only [w0, if_pos h3.symm]
    rw [h1, h2, hws, Matrix.mulVec_mulVec, ← g.comm, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC'one, zero_dotProduct])
  -- the cocycles `W_j`
  let e : Fin d → (cycComplex d).Cell → ZMod 2 := fun j =>
    (Sum.elim (fun i => if i = j then 1 else 0) 0 : Fin d ⊕ Fin d → ZMod 2)
  have hDe : ∀ j, (cycComplex d).bd.transpose.mulVec (e j) = 0 := fun j => cyc_bitT' j
  let α : Fin d → G.Cell × (cycComplex d).Cell → ZMod 2 := fun j p => γ p.1 * e j p.2
  let β : Fin d → (toricCopies M d).Cell × (cycComplex d).Cell → ZMod 2 :=
    fun j p => one_m p.1 * e j p.2
  let W : Fin d → (cone (g.tensorId (cycComplex d))).Cell → ZMod 2 := fun j =>
    Sum.elim (α j) (β j)
  have hWcocyc : ∀ j, (cone (g.tensorId (cycComplex d))).bd.transpose.mulVec (W j) = 0 := by
    intro j
    have hX : (tensor G (cycComplex d)).bd.transpose.mulVec (α j) +
        (g.tensorId (cycComplex d)).mat.transpose.mulVec (β j) = 0 := by
      funext p
      obtain ⟨u, v⟩ := p
      have h1 := tensor_bdT_mulVec (α j) u v
      have h2 := tensorId_matT_mulVec (D := cycComplex d) g (β j) u v
      show (tensor G (cycComplex d)).bd.transpose.mulVec (α j) (u, v) +
        (g.tensorId (cycComplex d)).mat.transpose.mulVec (β j) (u, v) = 0
      rw [h1, h2]
      show G.bd.transpose.mulVec (fun u' => γ u' * e j v) u +
        (cycComplex d).bd.transpose.mulVec (fun v' => γ u * e j v') v +
        g.mat.transpose.mulVec (fun q => one_m q * e j v) u = 0
      rw [mulVec_mul_const, mulVec_const_mul, mulVec_mul_const, hDe j, ← hγ]
      simp only [Pi.zero_apply, mul_zero, add_zero]
      exact CharTwo.add_self_eq_zero _
    have hY : (tensor (toricCopies M d) (cycComplex d)).bd.transpose.mulVec (β j) = 0 := by
      funext p
      obtain ⟨q, v⟩ := p
      have h1 := tensor_bdT_mulVec (β j) q v
      show (tensor (toricCopies M d) (cycComplex d)).bd.transpose.mulVec (β j) (q, v) = 0
      rw [h1]
      show (toricCopies M d).bd.transpose.mulVec (fun q' => one_m q' * e j v) q +
        (cycComplex d).bd.transpose.mulVec (fun v' => one_m q * e j v') v = 0
      rw [mulVec_mul_const, mulVec_const_mul, hDe j, hC'one]
      simp
    have := cone_bdT_mulVec (g.tensorId (cycComplex d)) (α j) (β j)
    rw [hX, hY] at this
    exact this.trans Sum.elim_zero_zero
  -- each `W_j` pairs to `1` with `Z̄`
  have hWZ : ∀ j, W j ⬝ᵥ inclVec (g.tensorId (cycComplex d))
      (tensorVec (checkVec (Pi.single (m, h) 1)) (repBitVec fun _ => 1)) = 1 := by
    intro j
    show ∑ p : (G.Cell × (Fin d ⊕ Fin d)) ⊕
        (((Fin M × Fin d) ⊕ (Fin M × Fin d)) × (Fin d ⊕ Fin d)),
      (Sum.elim (fun p : G.Cell × (Fin d ⊕ Fin d) =>
          γ p.1 * (Sum.elim (fun i => if i = j then 1 else 0) 0 : Fin d ⊕ Fin d → ZMod 2) p.2)
        (fun p : ((Fin M × Fin d) ⊕ (Fin M × Fin d)) × (Fin d ⊕ Fin d) =>
          (Sum.elim 0 (fun p => if p.1 = m then 1 else 0) :
            (Fin M × Fin d) ⊕ (Fin M × Fin d) → ZMod 2) p.1 *
          (Sum.elim (fun i => if i = j then 1 else 0) 0 : Fin d ⊕ Fin d → ZMod 2) p.2)) p *
      (Sum.elim 0 (fun p : ((Fin M × Fin d) ⊕ (Fin M × Fin d)) × (Fin d ⊕ Fin d) =>
          (Sum.elim 0 (Pi.single (m, h) 1) : (Fin M × Fin d) ⊕ (Fin M × Fin d) → ZMod 2) p.1 *
          (Sum.elim (fun _ => 1) 0 : Fin d ⊕ Fin d → ZMod 2) p.2) :
        (G.Cell × (Fin d ⊕ Fin d)) ⊕ (((Fin M × Fin d) ⊕ (Fin M × Fin d)) × (Fin d ⊕ Fin d)) →
          ZMod 2) p = 1
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
      Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.sum_eq_single m]
    · rw [Finset.sum_eq_single h]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      · intro k _ hk
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [Pi.single_apply, hk]
      · simp
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => ?_
      simp [hm']
    · simp
  obtain ⟨y, _, hyz⟩ := hz
  have hWz : ∀ j, W j ⬝ᵥ z = 1 := by
    intro j
    have h0 : W j ⬝ᵥ (z + inclVec (g.tensorId (cycComplex d))
        (tensorVec (checkVec (Pi.single (m, h) 1)) (repBitVec fun _ => 1))) = 0 := by
      rw [hyz, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWcocyc j, zero_dotProduct]
    rw [dotProduct_add, hWZ j] at h0
    exact zmod2_add_eq_zero' _ h0
  -- a support cell of `z` on each column `j`
  let dc : (cone (g.tensorId (cycComplex d))).Cell → (cycComplex d).Cell :=
    Sum.elim (fun p => p.2) (fun p => p.2)
  have hex : ∀ j, ∃ p, z p ≠ 0 ∧ dc p = Sum.inl j := by
    intro j
    have h1 : W j ⬝ᵥ z ≠ 0 := by rw [hWz j]; exact one_ne_zero
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    refine ⟨p, right_ne_zero_of_mul hp, ?_⟩
    have hWp : W j p ≠ 0 := left_ne_zero_of_mul hp
    rcases p with ⟨u, v⟩ | ⟨q, v⟩
    · have hev : e j v ≠ 0 := right_ne_zero_of_mul hWp
      show v = Sum.inl j
      rcases v with i | i
      · have : i = j := by by_contra hij; exact hev (by simp [e, hij])
        rw [this]
      · exact absurd rfl hev
    · have hev : e j v ≠ 0 := right_ne_zero_of_mul hWp
      show v = Sum.inl j
      rcases v with i | i
      · have : i = j := by by_contra hij; exact hev (by simp [e, hij])
        rw [this]
      · exact absurd rfl hev
  choose p hpz hpd using hex
  unfold wt
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin d)))
    (t := Finset.univ.filter fun a => z a ≠ 0) p
    (fun j _ => by simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; exact hpz j)
    (fun j _ k _ hjk => by
      have := hpd j
      rw [hjk, hpd k] at this
      exact (Sum.inl_injective this).symm)
  simpa using hcard
