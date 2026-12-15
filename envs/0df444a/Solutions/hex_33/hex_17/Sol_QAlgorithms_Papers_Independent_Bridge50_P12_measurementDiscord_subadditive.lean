-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Bridge50.P12.measurementDiscord_subadditive
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:54:20.861881+00:00
-- url     : https://prove2.me/submissions/3b3e4dac-e134-4741-a48d-25f06f35eec0

import Definitions.hex_90.hex_07.Def_QAlgorithms_Papers_Independent_Bridge50_P12

noncomputable section
open scoped Matrix ComplexConjugate ComplexOrder ENNReal Kronecker
attribute [local instance] Classical.propDecidable Classical.decEq
open QAlgorithms QAlgorithms.Papers.Independent.Bridge50.P12

section EV
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma md_aeval_eigen (A : Matrix n n ℂ) (v : n → ℂ) (μ : ℝ)
    (hv : A.mulVec v = (μ : ℂ) • v) (q : Polynomial ℝ) :
    (Polynomial.aeval A q).mulVec v = ((q.eval μ : ℝ) : ℂ) • v := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, Matrix.add_mulVec, hp, hq, add_smul]
  | monomial m c =>
    have hpow : ∀ m : ℕ, (A ^ m).mulVec v = ((μ ^ m : ℝ) : ℂ) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul]
        push_cast; ring_nf
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have : (algebraMap ℝ (Matrix n n ℂ) c * A ^ m).mulVec v = ((c * μ ^ m : ℝ) : ℂ) • v := by
      rw [← Matrix.mulVec_mulVec, hpow]
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, ← Complex.coe_smul c, smul_smul]
      push_cast; rfl
    exact this

lemma md_cfc_eigen (A : Matrix n n ℂ) (hA : A.IsHermitian) (v : n → ℂ) (μ : ℝ)
    (hv : A.mulVec v = (μ : ℂ) • v) (f : ℝ → ℝ) :
    (cfc f A).mulVec v = ((f μ : ℝ) : ℂ) • v := by
  classical
  have hsa : IsSelfAdjoint A := hA
  have hfin : (spectrum ℝ A).Finite := Matrix.finite_real_spectrum
  let σ : Finset ℝ := insert μ hfin.toFinset
  let q : Polynomial ℝ := Lagrange.interpolate σ id f
  have hq : ∀ x ∈ σ, q.eval x = f x := by
    intro x hx
    exact Lagrange.eval_interpolate_at_node f Function.injective_id.injOn hx
  have h1 : cfc f A = cfc (fun x => q.eval x) A := by
    apply cfc_congr
    intro x hx
    exact (hq x (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hx))).symm
  rw [h1, cfc_polynomial q A hsa, md_aeval_eigen A v μ hv q,
    hq μ (Finset.mem_insert_self _ _)]
end EV

lemma md_trace_cfc {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (hWV : W * V = 1) (hVW : V * W = 1) (μ : κ → ℝ)
    (hv : ∀ j, A *ᵥ (fun i => V i j) = (μ j : ℂ) • (fun i => V i j)) (f : ℝ → ℝ) :
    Matrix.trace (cfc f A) = ∑ j, ((f (μ j) : ℝ) : ℂ) := by
  have hcol : cfc f A * V = V * Matrix.diagonal (fun j => ((f (μ j) : ℝ) : ℂ)) := by
    ext i j
    have := congrFun (md_cfc_eigen A hA (fun i => V i j) (μ j) (hv j) f) i
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [Matrix.mul_apply, this, mul_comm]
  calc Matrix.trace (cfc f A) = Matrix.trace (cfc f A * V * W) := by
        rw [Matrix.mul_assoc, hVW, Matrix.mul_one]
    _ = Matrix.trace (V * Matrix.diagonal (fun j => ((f (μ j) : ℝ) : ℂ)) * W) := by rw [hcol]
    _ = Matrix.trace (W * V * Matrix.diagonal (fun j => ((f (μ j) : ℝ) : ℂ))) := by
      rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
    _ = ∑ j, ((f (μ j) : ℝ) : ℂ) := by rw [hWV, Matrix.one_mul, Matrix.trace_diagonal]

/-- entropy from a diagonalisation -/
lemma md_vn_diag {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (V : Matrix ι κ ℂ) (W : Matrix κ ι ℂ) (hWV : W * V = 1) (hVW : V * W = 1) (μ : κ → ℝ)
    (hAV : A * V = V * Matrix.diagonal (fun j => ((μ j : ℝ) : ℂ))) :
    vnEntropy A = -∑ j, μ j * Real.logb 2 (μ j) := by
  have hv : ∀ j, A *ᵥ (fun i => V i j) = (μ j : ℂ) • (fun i => V i j) := by
    intro j; ext i
    have := congrFun (congrFun hAV i) j
    rw [Matrix.mul_diagonal] at this
    simp only [Matrix.mul_apply] at this
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [this, mul_comm]
  unfold vnEntropy
  rw [md_trace_cfc A hA V W hWV hVW μ hv, Complex.re_sum]
  simp

lemma md_herm_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    A * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = (hA.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j => ((hA.eigenvalues j : ℝ) : ℂ)) := by
  have e := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at e
  have h2 := congrArg (· * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) e
  
  rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.mul_one]
  rfl

lemma md_xlogx_mul (x y : ℝ) :
    x * y * Real.logb 2 (x * y) = y * (x * Real.logb 2 x) + x * (y * Real.logb 2 y) := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  rcases eq_or_ne y 0 with hy | hy
  · simp [hy]
  rw [Real.logb_mul hx hy]; ring

lemma md_trace_re_eig {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X.trace.re = ∑ i, hX.eigenvalues i := by
  rw [hX.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp

lemma md_vn_kron {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype τ] [DecidableEq τ]
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (e : τ ≃ ι × κ) (Z : Matrix τ τ ℂ) (hZ : Z = (X ⊗ₖ Y).submatrix e e) :
    vnEntropy Z = Y.trace.re * vnEntropy X + X.trace.re * vnEntropy Y := by
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ) with hUdef
  set U2 : Matrix κ κ ℂ := (hY.eigenvectorUnitary : Matrix κ κ ℂ) with hU2def
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU2 : star U2 * U2 = 1 := Unitary.coe_star_mul_self _
  have hU2' : U2 * star U2 = 1 := Unitary.coe_mul_star_self _
  set V : Matrix τ (ι × κ) ℂ := (U ⊗ₖ U2).submatrix e id
  set W : Matrix (ι × κ) τ ℂ := (star U ⊗ₖ star U2).submatrix id e
  have hWV : W * V = 1 := by
    simp only [W, V]
    rw [← Matrix.submatrix_mul _ _ id e id e.bijective, ← Matrix.mul_kronecker_mul, hU, hU2,
      Matrix.one_kronecker_one]
    simp
  have hVW : V * W = 1 := by
    simp only [W, V]
    rw [← Matrix.submatrix_mul _ _ e id e Function.bijective_id, ← Matrix.mul_kronecker_mul, hU', hU2',
      Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hZH : Z.IsHermitian := by
    rw [hZ]; unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, hX.eq, hY.eq]
  have hD := md_herm_diag X hX
  have hD2 := md_herm_diag Y hY
  have hZV : Z * V = V * Matrix.diagonal (fun p : ι × κ =>
      (((hX.eigenvalues p.1 * hY.eigenvalues p.2 : ℝ)) : ℂ)) := by
    rw [hZ]
    simp only [V]
    rw [← Matrix.submatrix_mul _ _ e e id e.bijective, ← Matrix.mul_kronecker_mul, hD, hD2,
      Matrix.mul_kronecker_mul, Matrix.diagonal_kronecker_diagonal]
    rw [Matrix.submatrix_mul _ _ e id id Function.bijective_id]
    congr 1
    ext p q
    simp [Matrix.diagonal_apply]
  rw [md_vn_diag Z hZH V W hWV hVW _ hZV, md_vn_diag X hX U (star U) hU hU' _ hD,
    md_vn_diag Y hY U2 (star U2) hU2 hU2' _ hD2, md_trace_re_eig X hX, md_trace_re_eig Y hY,
    Fintype.sum_prod_type]
  simp_rw [md_xlogx_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.mul_sum]
  ring

lemma md_trace_real {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
    X.trace = ((X.trace.re : ℝ) : ℂ) := by
  rw [md_trace_re_eig X hX, hX.trace_eq_sum_eigenvalues]
  push_cast; rfl

lemma md_herm_smul {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (hX : X.IsHermitian) (r : ℝ) :
    (((r : ℝ) : ℂ) • X).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, hX.eq]
  simp

lemma md_wE_kron {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    weightedOutcomeEntropy (X ⊗ₖ Y) =
      Y.trace.re * weightedOutcomeEntropy X + X.trace.re * weightedOutcomeEntropy Y := by
  have htr : (X ⊗ₖ Y).trace.re = X.trace.re * Y.trace.re := by
    rw [Matrix.trace_kronecker, md_trace_real X hX, md_trace_real Y hY]
    simp
  unfold weightedOutcomeEntropy
  simp only [htr]
  set p := X.trace.re
  set q := Y.trace.re
  by_cases hp : p = 0
  · simp [hp]
  by_cases hq : q = 0
  · simp [hq]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  simp only [hp, hq, hpq, if_false]
  have hk : (((p * q)⁻¹ : ℝ) : ℂ) • (X ⊗ₖ Y) = (((p⁻¹ : ℝ) : ℂ) • X) ⊗ₖ (((q⁻¹ : ℝ) : ℂ) • Y) := by
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, mul_inv]
    push_cast; ring_nf
  rw [hk]
  have h1 : ((((p⁻¹ : ℝ) : ℂ) • X).trace).re = 1 := by
    rw [Matrix.trace_smul, md_trace_real X hX]
    simp only [smul_eq_mul]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact inv_mul_cancel₀ hp
  have h2 : ((((q⁻¹ : ℝ) : ℂ) • Y).trace).re = 1 := by
    rw [Matrix.trace_smul, md_trace_real Y hY]
    simp only [smul_eq_mul]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    exact inv_mul_cancel₀ hq
  rw [md_vn_kron _ _ (md_herm_smul X hX p⁻¹) (md_herm_smul Y hY q⁻¹) (Equiv.refl _) _
    (by ext a b; simp), h1, h2]
  ring

lemma md_traceRight_eq_sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    QAlgorithms.traceRight M = ∑ h : β,
      (Matrix.of fun (r : α × β) (a : α) => if r = (a, h) then (1 : ℂ) else 0)ᴴ * M *
      (Matrix.of fun (r : α × β) (a : α) => if r = (a, h) then (1 : ℂ) else 0) := by
  ext j k
  simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [apply_ite, ite_mul]

lemma md_traceLeft_eq_sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) :
    QAlgorithms.traceLeft M = ∑ h : α,
      (Matrix.of fun (r : α × β) (b : β) => if r = (h, b) then (1 : ℂ) else 0)ᴴ * M *
      (Matrix.of fun (r : α × β) (b : β) => if r = (h, b) then (1 : ℂ) else 0) := by
  ext j k
  simp only [QAlgorithms.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [apply_ite, ite_mul]

lemma md_traceRight_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceRight M).PosSemidef := by
  rw [md_traceRight_eq_sum]
  exact Matrix.posSemidef_sum _ fun h _ => hM.conjTranspose_mul_mul_same _

lemma md_traceLeft_psd {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matrix (α × β) (α × β) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceLeft M).PosSemidef := by
  rw [md_traceLeft_eq_sum]
  exact Matrix.posSemidef_sum _ fun h _ => hM.conjTranspose_mul_mul_same _

lemma md_trace_traceRight {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : (QAlgorithms.traceRight M).trace = M.trace := by
  simp [QAlgorithms.traceRight, Matrix.trace, Fintype.sum_prod_type]

lemma md_trace_traceLeft {α β : Type} [Fintype α] [Fintype β]
    (M : Matrix (α × β) (α × β) ℂ) : (QAlgorithms.traceLeft M).trace = M.trace := by
  simp [QAlgorithms.traceLeft, Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma md_entry {O B : Type} [Fintype B] {f : O → Matrix B B ℂ} {S : Matrix B B ℂ}
    (h : HasSum f S) (i j : B) : HasSum (fun k => f k i j) (S i j) :=
  (Pi.hasSum.mp ((Pi.hasSum.mp h) i)) j

lemma md_trace_hasSum {O A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    (ρ : Matrix (A × B) (A × B) ℂ) {f : O → Matrix B B ℂ} {S : Matrix B B ℂ} (h : HasSum f S) :
    HasSum (fun k => (ρ * ((1 : Matrix A A ℂ) ⊗ₖ f k)).trace) (ρ * ((1 : Matrix A A ℂ) ⊗ₖ S)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply hasSum_sum; intro x _
  apply hasSum_sum; intro y _
  simp only [Matrix.kroneckerMap_apply]
  exact ((md_entry h _ _).mul_left _).mul_left _

/-- conditional unnormalised state -/
def mdX {A B O : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (M : O → Matrix B B ℂ) (k : O) : Matrix A A ℂ :=
  traceRight ((Matrix.kronecker (1 : Matrix A A ℂ) (M k)) * ρ *
      (Matrix.kronecker (1 : Matrix A A ℂ) (M k))ᴴ)

lemma md_X_psd {A B O : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) (M : O → Matrix B B ℂ) (k : O) :
    (mdX ρ M k).PosSemidef :=
  md_traceRight_psd _ (hρ.mul_mul_conjTranspose_same _)

lemma md_X_trace_hasSum {A B O : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityMatrix ρ) (M : O → Matrix B B ℂ)
    (hM : HasSum (fun k => (M k)ᴴ * M k) (1 : Matrix B B ℂ)) :
    HasSum (fun k => (mdX ρ M k).trace.re) 1 := by
  have h := Complex.hasSum_re (md_trace_hasSum ρ hM)
  rw [Matrix.one_kronecker_one, Matrix.mul_one, hρ.2] at h
  convert h using 2 with k
  rw [mdX, md_trace_traceRight, Matrix.trace_mul_cycle]
  simp only [Matrix.kronecker]
  rw [Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_mul_comm]
  simp

lemma md_wE_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : X.PosSemidef) :
    0 ≤ weightedOutcomeEntropy X := by
  have hH := hX.isHermitian
  unfold weightedOutcomeEntropy
  set p := X.trace.re with hp
  by_cases h0 : p = 0
  · simp [h0]
  simp only [h0, if_false]
  have hl := hX.eigenvalues_nonneg
  have hpsum : p = ∑ i, hH.eigenvalues i := md_trace_re_eig X hH
  have hp0 : 0 < p := lt_of_le_of_ne (hpsum ▸ Finset.sum_nonneg fun i _ => hl i) (Ne.symm h0)
  set U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hD := md_herm_diag X hH
  have hD' : (((p⁻¹ : ℝ) : ℂ) • X) * U = U * Matrix.diagonal
      (fun j => (((p⁻¹ * hH.eigenvalues j : ℝ)) : ℂ)) := by
    rw [Matrix.smul_mul, hD, ← Matrix.mul_smul]
    congr 1
    ext i j
    simp [Matrix.diagonal_apply]
  rw [md_vn_diag _ (md_herm_smul X hH _) U (star U) hU hU' _ hD']
  apply mul_nonneg hp0.le
  rw [neg_nonneg]
  apply Finset.sum_nonpos
  intro i _
  have h1 : 0 ≤ p⁻¹ * hH.eigenvalues i := mul_nonneg (inv_nonneg.mpr hp0.le) (hl i)
  have h2 : p⁻¹ * hH.eigenvalues i ≤ 1 := by
    rw [inv_mul_le_one₀ hp0, hpsum]
    exact Finset.single_le_sum (f := hH.eigenvalues) (fun j _ => hl j) (Finset.mem_univ i)
  exact mul_nonpos_of_nonneg_of_nonpos h1 (Real.logb_nonpos one_lt_two h1 h2)

section prod
variable {A B A2 B2 : Type} [Fintype A] [Fintype B] [Fintype A2] [Fintype B2]
    [DecidableEq A] [DecidableEq B] [DecidableEq A2] [DecidableEq B2]

lemma md_grouped_eq (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (A2 × B2) (A2 × B2) ℂ) :
    groupedBipartiteProduct ρ σ =
      (ρ ⊗ₖ σ).submatrix (Equiv.prodProdProdComm A A2 B B2) (Equiv.prodProdProdComm A A2 B B2) := by
  ext p q
  simp [groupedBipartiteProduct]

lemma md_oneK_eq (M : Matrix B B ℂ) (N : Matrix B2 B2 ℂ) :
    (1 : Matrix (A × A2) (A × A2) ℂ) ⊗ₖ (M ⊗ₖ N) =
      (((1 : Matrix A A ℂ) ⊗ₖ M) ⊗ₖ ((1 : Matrix A2 A2 ℂ) ⊗ₖ N)).submatrix
        (Equiv.prodProdProdComm A A2 B B2) (Equiv.prodProdProdComm A A2 B B2) := by
  ext ⟨⟨a, c⟩, ⟨b, d⟩⟩ ⟨⟨a', c'⟩, ⟨b', d'⟩⟩
  simp [Matrix.one_apply]
  by_cases h1 : a = a' <;> by_cases h2 : c = c' <;> simp [h1, h2]

lemma md_traceLeft_grouped (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (A2 × B2) (A2 × B2) ℂ) :
    traceLeft (groupedBipartiteProduct ρ σ) = traceLeft ρ ⊗ₖ traceLeft σ := by
  ext ⟨b, d⟩ ⟨b', d'⟩
  simp [traceLeft, groupedBipartiteProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma md_X_grouped (ρ : Matrix (A × B) (A × B) ℂ) (σ : Matrix (A2 × B2) (A2 × B2) ℂ)
    {O O2 : Type} (M : O → Matrix B B ℂ) (N : O2 → Matrix B2 B2 ℂ) (kl : O × O2) :
    mdX (groupedBipartiteProduct ρ σ) (fun kl => M kl.1 ⊗ₖ N kl.2) kl =
      mdX ρ M kl.1 ⊗ₖ mdX σ N kl.2 := by
  set e := Equiv.prodProdProdComm A A2 B B2
  have h1 : (Matrix.kronecker (1 : Matrix (A × A2) (A × A2) ℂ) (M kl.1 ⊗ₖ N kl.2)) *
      groupedBipartiteProduct ρ σ *
      (Matrix.kronecker (1 : Matrix (A × A2) (A × A2) ℂ) (M kl.1 ⊗ₖ N kl.2))ᴴ =
      ((((1 : Matrix A A ℂ) ⊗ₖ M kl.1) * ρ * ((1 : Matrix A A ℂ) ⊗ₖ M kl.1)ᴴ) ⊗ₖ
        (((1 : Matrix A2 A2 ℂ) ⊗ₖ N kl.2) * σ * ((1 : Matrix A2 A2 ℂ) ⊗ₖ N kl.2)ᴴ)).submatrix e e := by
    have := md_oneK_eq (A := A) (A2 := A2) (M kl.1) (N kl.2)
    simp only [Matrix.kronecker] at this ⊢
    rw [this, md_grouped_eq, Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ e e e e.bijective, ← Matrix.submatrix_mul _ _ e e e e.bijective,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  unfold mdX
  rw [h1]
  ext ⟨a, c⟩ ⟨a', c'⟩
  simp [traceRight, e, Fintype.sum_prod_type, Finset.sum_mul_sum]

lemma md_cprod {O O2 : Type} {u : O → ℂ} {v : O2 → ℂ} {x y : ℂ}
    (h1 : HasSum u x) (h2 : HasSum v y) : HasSum (fun kl : O × O2 => u kl.1 * v kl.2) (x * y) := by
  have s1 : Summable fun k => ‖u k‖ := (summable_norm_iff (E := ℂ)).mpr h1.summable
  have s2 : Summable fun k => ‖v k‖ := (summable_norm_iff (E := ℂ)).mpr h2.summable
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

lemma md_prod_hasSum {O O2 : Type} {f : O → Matrix B B ℂ} {g : O2 → Matrix B2 B2 ℂ}
    (hf : HasSum f 1) (hg : HasSum g 1) :
    HasSum (fun kl : O × O2 => f kl.1 ⊗ₖ g kl.2) 1 := by
  have key : HasSum (fun kl : O × O2 => f kl.1 ⊗ₖ g kl.2)
      ((1 : Matrix B B ℂ) ⊗ₖ (1 : Matrix B2 B2 ℂ)) := by
    refine Pi.hasSum.mpr fun bd => Pi.hasSum.mpr fun bd' => ?_
    have := md_cprod (md_entry hf bd.1 bd'.1) (md_entry hg bd.2 bd'.2)
    simp only [Matrix.kroneckerMap_apply]
    exact this
  rwa [Matrix.one_kronecker_one] at key

end prod

lemma md_exists_ne {O : Type} {p : O → ℝ} (h : HasSum p 1) : ∃ k, p k ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have : HasSum p 0 := by
    have : p = fun _ => 0 := funext hc
    rw [this]; exact hasSum_zero
  exact one_ne_zero (h.unique this)

lemma md_tsum_le {O O2 : Type} (w p : O → ℝ) (v q : O2 → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hv : ∀ l, 0 ≤ v l) (hp : ∀ k, 0 ≤ p k) (hq : ∀ l, 0 ≤ q l)
    (hpS : HasSum p 1) (hqS : HasSum q 1) :
    ∑' kl : O × O2, (q kl.2 * w kl.1 + p kl.1 * v kl.2) ≤ ∑' k, w k + ∑' l, v l := by
  have hW : 0 ≤ ∑' k, w k := tsum_nonneg hw
  have hV : 0 ≤ ∑' l, v l := tsum_nonneg hv
  by_cases hS : Summable fun kl : O × O2 => q kl.2 * w kl.1 + p kl.1 * v kl.2
  swap
  · rw [tsum_eq_zero_of_not_summable hS]; linarith
  obtain ⟨l0, hl0⟩ := md_exists_ne hqS
  obtain ⟨k0, hk0⟩ := md_exists_ne hpS
  have sw : Summable w := by
    have h1 : Summable fun k => q l0 * w k + p k * v l0 :=
      hS.comp_injective (i := fun k : O => (k, l0)) (fun a b h => by simpa using h)
    have h2 : Summable fun k => q l0 * w k :=
      Summable.of_nonneg_of_le (fun k => mul_nonneg (hq l0) (hw k))
        (fun k => le_add_of_nonneg_right (mul_nonneg (hp k) (hv l0))) h1
    have h3 := h2.mul_left (q l0)⁻¹
    refine h3.congr fun k => ?_
    field_simp
  have sv : Summable v := by
    have h1 : Summable fun l => q l * w k0 + p k0 * v l :=
      hS.comp_injective (i := fun l : O2 => (k0, l)) (fun a b h => by simpa using h)
    have h2 : Summable fun l => p k0 * v l :=
      Summable.of_nonneg_of_le (fun l => mul_nonneg (hp k0) (hv l))
        (fun l => le_add_of_nonneg_left (mul_nonneg (hq l) (hw k0))) h1
    have h3 := h2.mul_left (p k0)⁻¹
    refine h3.congr fun l => ?_
    field_simp
  have nw : Summable fun k => ‖w k‖ := sw.congr fun k => (Real.norm_of_nonneg (hw k)).symm
  have nv : Summable fun l => ‖v l‖ := sv.congr fun l => (Real.norm_of_nonneg (hv l)).symm
  have nq : Summable fun l => ‖q l‖ := hqS.summable.congr fun l => (Real.norm_of_nonneg (hq l)).symm
  have np : Summable fun k => ‖p k‖ := hpS.summable.congr fun k => (Real.norm_of_nonneg (hp k)).symm
  have e1 := tsum_mul_tsum_of_summable_norm nw nq
  have e2 := tsum_mul_tsum_of_summable_norm np nv
  rw [hqS.tsum_eq] at e1
  rw [hpS.tsum_eq] at e2
  rw [Summable.tsum_add (summable_mul_of_summable_norm nw nq |>.congr fun kl => mul_comm _ _)
    (summable_mul_of_summable_norm np nv)]
  have : ∑' kl : O × O2, q kl.2 * w kl.1 = ∑' kl : O × O2, w kl.1 * q kl.2 :=
    tsum_congr fun kl => mul_comm _ _
  rw [this, ← e1, ← e2]
  linarith

def mdSet {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {x : ℝ | ∃ (O : Type) (M : O → Matrix B B ℂ),
      HasSum (fun k => (M k)ᴴ * M k) (1 : Matrix B B ℂ) ∧
      x = measuredConditionalEntropy ρ M}

lemma md_discord_eq {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    measurementDiscord ρ = vnEntropy (traceLeft ρ) - vnEntropy ρ + sInf (mdSet ρ) := rfl

lemma md_mCE_eq {A B O : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (M : O → Matrix B B ℂ) :
    measuredConditionalEntropy ρ M = ∑' k, weightedOutcomeEntropy (mdX ρ M k) := rfl

lemma mdSet_nonempty {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : (mdSet ρ).Nonempty :=
  ⟨_, Unit, fun _ => 1, by
    have := hasSum_fintype (fun _ : Unit => ((1 : Matrix B B ℂ))ᴴ * (1 : Matrix B B ℂ))
    simpa using this, rfl⟩

lemma mdSet_nonneg {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : ρ.PosSemidef) : ∀ x ∈ mdSet ρ, 0 ≤ x := by
  rintro x ⟨O, M, _, rfl⟩
  rw [md_mCE_eq]
  exact tsum_nonneg fun k => md_wE_nonneg _ (md_X_psd ρ hρ M k)

theorem solution {A B A2 B2 : Type}
    [Fintype A] [Fintype B] [Fintype A2] [Fintype B2]
    [DecidableEq A] [DecidableEq B] [DecidableEq A2] [DecidableEq B2]
    [Nonempty A] [Nonempty B] [Nonempty A2] [Nonempty B2]
    (rho : Matrix (A × B) (A × B) ℂ) (sigma : Matrix (A2 × B2) (A2 × B2) ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma) :
    measurementDiscord (groupedBipartiteProduct rho sigma) ≤
      measurementDiscord rho + measurementDiscord sigma := by
  set G := groupedBipartiteProduct rho sigma with hG
  have hGpsd : G.PosSemidef := by
    rw [hG, md_grouped_eq]
    exact (hrho.1.kronecker hsigma.1).submatrix _
  have hρH := hrho.1.isHermitian
  have hσH := hsigma.1.isHermitian
  have tρ : rho.trace.re = 1 := by rw [hrho.2]; simp
  have tσ : sigma.trace.re = 1 := by rw [hsigma.2]; simp
  -- entropies
  have hvG : vnEntropy G = vnEntropy rho + vnEntropy sigma := by
    rw [md_vn_kron rho sigma hρH hσH _ G (md_grouped_eq rho sigma), tρ, tσ]; ring
  have hLρ := (md_traceLeft_psd rho hrho.1).isHermitian
  have hLσ := (md_traceLeft_psd sigma hsigma.1).isHermitian
  have hvL : vnEntropy (traceLeft G) = vnEntropy (traceLeft rho) + vnEntropy (traceLeft sigma) := by
    rw [md_vn_kron _ _ hLρ hLσ (Equiv.refl _) (traceLeft G)
      (by rw [hG, md_traceLeft_grouped]; ext p q; simp)]
    rw [md_trace_traceLeft, md_trace_traceLeft, tρ, tσ]; ring
  -- infimum
  have key : ∀ x ∈ mdSet rho, ∀ y ∈ mdSet sigma, ∃ z ∈ mdSet G, z ≤ x + y := by
    rintro x ⟨O, M, hM, rfl⟩ y ⟨O2, N, hN, rfl⟩
    refine ⟨_, ⟨O × O2, fun kl => M kl.1 ⊗ₖ N kl.2, ?_, rfl⟩, ?_⟩
    · have := md_prod_hasSum hM hN
      refine this.congr_fun ?_
      intro kl
      simp only
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    · rw [md_mCE_eq, md_mCE_eq, md_mCE_eq]
      have hrw : ∀ kl : O × O2, weightedOutcomeEntropy (mdX G (fun kl => M kl.1 ⊗ₖ N kl.2) kl) =
          (mdX sigma N kl.2).trace.re * weightedOutcomeEntropy (mdX rho M kl.1) +
          (mdX rho M kl.1).trace.re * weightedOutcomeEntropy (mdX sigma N kl.2) := by
        intro kl
        rw [hG, md_X_grouped]
        exact md_wE_kron _ _ (md_X_psd rho hrho.1 M kl.1).isHermitian
          (md_X_psd sigma hsigma.1 N kl.2).isHermitian
      simp_rw [hrw]
      exact md_tsum_le _ _ _ _
        (fun k => md_wE_nonneg _ (md_X_psd rho hrho.1 M k))
        (fun l => md_wE_nonneg _ (md_X_psd sigma hsigma.1 N l))
        (fun k => (md_X_psd rho hrho.1 M k).trace_nonneg |> fun h => by
          have := Complex.nonneg_iff.mp h; exact this.1)
        (fun l => (md_X_psd sigma hsigma.1 N l).trace_nonneg |> fun h => by
          have := Complex.nonneg_iff.mp h; exact this.1)
        (md_X_trace_hasSum rho hrho M hM) (md_X_trace_hasSum sigma hsigma N hN)
  have bG : BddBelow (mdSet G) := ⟨0, fun x hx => mdSet_nonneg G hGpsd x hx⟩
  have h1 : ∀ x ∈ mdSet rho, ∀ y ∈ mdSet sigma, sInf (mdSet G) ≤ x + y := by
    intro x hx y hy
    obtain ⟨z, hz, hzle⟩ := key x hx y hy
    exact (csInf_le bG hz).trans hzle
  have h2 : ∀ y ∈ mdSet sigma, sInf (mdSet G) - y ≤ sInf (mdSet rho) := fun y hy =>
    le_csInf (mdSet_nonempty rho) fun x hx => by linarith [h1 x hx y hy]
  have h3 : sInf (mdSet G) - sInf (mdSet rho) ≤ sInf (mdSet sigma) :=
    le_csInf (mdSet_nonempty sigma) fun y hy => by linarith [h2 y hy]
  rw [md_discord_eq, md_discord_eq, md_discord_eq, hvG, hvL]
  linarith
