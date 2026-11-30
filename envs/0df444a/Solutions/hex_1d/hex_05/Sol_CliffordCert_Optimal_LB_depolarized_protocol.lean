-- Prove2me | solution 1 for CliffordCert.Optimal.LB.depolarized_protocol
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:25:59.331207+00:00
-- url     : https://prove2.me/submissions/8a1d586f-c9bc-4638-b355-2ff841d9ea0b

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder Kronecker
open CliffordCert.Optimal
namespace LCDAux
variable {J : Type} [Fintype J]
lemma ts_trace {m : ℕ} (A : Fin m → Mat J) :
    Matrix.trace (tensorStates A) = ∏ j, Matrix.trace (A j) := by
  simp only [tensorStates, Matrix.trace, Matrix.diag]
  rw [Fintype.prod_sum (fun j w => A j w w)]
lemma ts_psd [DecidableEq J] : ∀ {m : ℕ} (A : Fin m → Mat J), (∀ j, (A j).PosSemidef) →
    (tensorStates A).PosSemidef := by
  intro m
  induction m with
  | zero =>
    intro A _
    have : tensorStates A = 1 := by
      ext x y
      have hxy : x = y := Subsingleton.elim _ _
      subst hxy; simp [tensorStates]
    rw [this]; exact Matrix.PosSemidef.one
  | succ m ih =>
    intro A hA
    have e : tensorStates A = (A 0 ⊗ₖ tensorStates (fun i : Fin m => A i.succ)).submatrix
        (fun x : Fin (m+1) → J => (x 0, fun i => x i.succ))
        (fun x : Fin (m+1) → J => (x 0, fun i => x i.succ)) := by
      ext x y
      simp [tensorStates, Matrix.kroneckerMap_apply, Fin.prod_univ_succ]
    rw [e]
    exact ((hA 0).kronecker (ih _ (fun i => hA i.succ))).submatrix _
lemma trace_mul_psd {I : Type} [Fintype I] [DecidableEq I] (A B : Mat I)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (Matrix.trace (A * B)).re := by
  open scoped MatrixOrder in
  obtain ⟨C, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same C).trace_nonneg).1
lemma born_mem {I : Type} [Fintype I] [DecidableEq I] (R E : Mat I) (hR : IsState R)
    (hE : IsEffect E) : 0 ≤ born R E ∧ born R E ≤ 1 := by
  refine ⟨trace_mul_psd R E hR.1 hE.1, ?_⟩
  have h := trace_mul_psd R (1 - E) hR.1 hE.2
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, hR.2] at h
  unfold born; simp at h; linarith
lemma chan_psd {I : Type} [Fintype I] [DecidableEq I] (Φ : Mat I →ₗ[ℂ] Mat J)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (ρ : Mat I) (hρ : ρ.PosSemidef) :
    (Φ ρ).PosSemidef := by
  have h1 := hΦ.1 1 (ρ.submatrix Prod.snd Prod.snd) (hρ.submatrix _)
  have h2 := h1.submatrix (fun j : J => ((0 : Fin 1), j))
  convert h2 using 1
  ext a b
  simp only [Matrix.submatrix_apply, QAlgorithms.idTensorSuperop]
  rfl
variable {I : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
def W (J : Type) [Fintype J] [DecidableEq J] : Mat J := ((Fintype.card J : ℂ))⁻¹ • (1 : Mat J)
def depol (Φ : Mat I →ₗ[ℂ] Mat J) (η : ℝ) : Mat I →ₗ[ℂ] Mat J :=
  ((1 - η : ℝ) : ℂ) • Φ + ((η : ℝ) : ℂ) •
    LinearMap.smulRight (Matrix.traceLinearMap I ℂ ℂ) (W J)
lemma depol_apply (Φ : Mat I →ₗ[ℂ] Mat J) (η : ℝ) (X : Mat I) :
    depol Φ η X = ((1 - η : ℝ) : ℂ) • Φ X + ((η : ℝ) : ℂ) • (Matrix.trace X • W J) := rfl
def ptr {r : ℕ} (X : Matrix (Fin r × I) (Fin r × I) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun a a' => ∑ i, X (a, i) (a', i)
lemma ptr_psd {r : ℕ} (X : Matrix (Fin r × I) (Fin r × I) ℂ) (hX : X.PosSemidef) :
    (ptr X).PosSemidef := by
  let K : I → Matrix (Fin r) (Fin r × I) ℂ := fun i => Matrix.of fun a p => if p = (a, i) then 1 else 0
  have e : ptr X = ∑ i, K i * X * (K i)ᴴ := by
    ext a a'
    simp [ptr, K, Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ (fun i _ => hX.mul_mul_conjTranspose_same _)
lemma W_psd [Nonempty J] : (W J).PosSemidef :=
  Matrix.PosSemidef.one.smul (by
    rw [show ((Fintype.card J : ℂ))⁻¹ = (((Fintype.card J : ℝ))⁻¹ : ℝ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (by positivity))
lemma depol_channel [Nonempty J] (Φ : Mat I →ₗ[ℂ] Mat J)
    (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    WildeQIT.EntBreaking.IsQuantumChannel (depol Φ η) := by
  constructor
  · intro r X hX
    have e : QAlgorithms.idTensorSuperop (depol Φ η) X =
        ((1 - η : ℝ) : ℂ) • QAlgorithms.idTensorSuperop Φ X + ((η : ℝ) : ℂ) • (ptr X ⊗ₖ W J) := by
      ext p q
      simp only [QAlgorithms.idTensorSuperop, depol_apply, Matrix.of_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.kroneckerMap_apply, ptr, Matrix.trace, Matrix.diag, smul_eq_mul]
    rw [e]
    refine Matrix.PosSemidef.add ((hΦ.1 r X hX).smul ?_) ((ptr_psd X hX).kronecker W_psd |>.smul ?_)
    · exact Complex.zero_le_real.mpr (by linarith)
    · exact Complex.zero_le_real.mpr hη
  · intro X
    rw [depol_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
      hΦ.2, W, Matrix.trace_smul, Matrix.trace_one]
    have : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [smul_eq_mul]
    field_simp
    push_cast; ring
lemma depol_state (Φ : Mat I →ₗ[ℂ] Mat J) (η : ℝ) (ρ : Mat I) (hρ : IsState ρ) :
    depol Φ η ρ = ((1 - η : ℝ) : ℂ) • Φ ρ + ((η : ℝ) : ℂ) • W J := by
  rw [depol_apply, hρ.2, one_smul]
lemma ts_expand {m : ℕ} (A : Fin m → Mat J) (B : Mat J) (α β : ℝ) :
    tensorStates (fun j => (α : ℂ) • A j + (β : ℂ) • B) =
      ∑ T : Finset (Fin m), ((α ^ T.card * β ^ (m - T.card) : ℝ) : ℂ) •
        tensorStates (fun j => if j ∈ T then A j else B) := by
  ext x y
  simp only [tensorStates, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_compl, Fintype.card_fin]
  have h : ∏ j, (if j ∈ T then A j else B) (x j) (y j) =
      (∏ j ∈ T, A j (x j) (y j)) * ∏ j ∈ Tᶜ, B (x j) (y j) := by
    rw [← Finset.prod_mul_prod_compl T]
    congr 1
    · exact Finset.prod_congr rfl (fun j hj => by simp [hj])
    · exact Finset.prod_congr rfl (fun j hj => by simp [Finset.mem_compl.mp hj])
  rw [h]; push_cast; ring
lemma born_sum {K : Type} [Fintype K] {α : Type} (s : Finset α) (c : α → ℝ) (M : α → Mat K)
    (E : Mat K) : born (∑ t ∈ s, ((c t : ℝ) : ℂ) • M t) E = ∑ t ∈ s, c t * born (M t) E := by
  unfold born
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
lemma W_state [Nonempty J] : IsState (W J) := by
  refine ⟨W_psd, ?_⟩
  rw [W, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
def depolP [Nonempty J] {m : ℕ} (P : Protocol I J m) (η : ℝ) (hη : 0 ≤ η) (hη1 : η ≤ 1) :
    Protocol I J m where
  encoder j := depol (P.encoder j) η
  channel j := depol_channel _ (P.channel j) η hη hη1
  effect := P.effect
  effect_valid := P.effect_valid
theorem main [Nonempty J] {m : ℕ} (P : Protocol I J m) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ P' : Protocol I J m, P'.effect = P.effect ∧
      (∀ j ρ, IsState ρ → (P'.encoder j ρ).PosDef) ∧
      ∀ ρ, IsState ρ → |acceptance P' ρ - acceptance P ρ| ≤ m * η := by
  refine ⟨depolP P η hη.le hη1, rfl, ?_, ?_⟩
  · intro j ρ hρ
    show (depol (P.encoder j) η ρ).PosDef
    rw [depol_state _ _ _ hρ]
    have hW : (((η : ℝ) : ℂ) • W J).PosDef := by
      rw [W, smul_smul]
      have : ((η : ℝ) : ℂ) * ((Fintype.card J : ℂ))⁻¹ = ((η / Fintype.card J : ℝ) : ℂ) := by
        push_cast; ring
      rw [this]
      exact Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by positivity))
    exact Matrix.PosDef.posSemidef_add
      ((chan_psd _ (P.channel j) ρ hρ.1).smul (Complex.zero_le_real.mpr (by linarith))) hW
  · intro ρ hρ
    set A : Fin m → Mat J := fun j => P.encoder j ρ with hA
    have hst : ∀ j, IsState (A j) := fun j =>
      ⟨chan_psd _ (P.channel j) ρ hρ.1, by simp only [hA]; rw [(P.channel j).2]; exact hρ.2⟩
    set c : Finset (Fin m) → ℝ := fun T => (1 - η) ^ T.card * η ^ (m - T.card) with hc
    set b : Finset (Fin m) → ℝ := fun T =>
      born (tensorStates (fun j => if j ∈ T then A j else W J)) P.effect with hb
    have key : acceptance (depolP P η hη.le hη1) ρ = ∑ T, c T * b T := by
      have e1 : acceptance (depolP P η hη.le hη1) ρ =
          born (tensorStates (fun j => ((1 - η : ℝ) : ℂ) • A j + ((η : ℝ) : ℂ) • W J)) P.effect := by
        show born (tensorStates (fun j => depol (P.encoder j) η ρ)) P.effect = _
        congr 2
        funext j
        exact depol_state _ _ _ hρ
      rw [e1, ts_expand, born_sum]
    have hbT : ∀ T, 0 ≤ b T ∧ b T ≤ 1 := by
      intro T
      refine born_mem _ _ ⟨ts_psd _ (fun j => ?_), ?_⟩ P.effect_valid
      · by_cases h : j ∈ T
        · simp only [h, if_true]; exact (hst j).1
        · simp only [h, if_false]; exact W_psd
      · rw [ts_trace]
        refine Finset.prod_eq_one (fun j _ => ?_)
        by_cases h : j ∈ T
        · simp only [h, if_true]; exact (hst j).2
        · simp only [h, if_false]; exact W_state.2
    have hcT : ∀ T, 0 ≤ c T := fun T => by
      have : 0 ≤ 1 - η := by linarith
      simp only [hc]; positivity
    have hsum : ∑ T, c T = 1 := by
      have h := Finset.sum_pow_mul_eq_add_pow (1 - η) η (Finset.univ : Finset (Fin m))
      rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
      simp only [hc]; rw [h]; simp
    have huniv : b Finset.univ = acceptance P ρ := by
      simp only [hb, Finset.mem_univ, if_true]; rfl
    have cuniv : c Finset.univ = (1 - η) ^ m := by
      simp only [hc, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Finset.univ)] at key hsum
    rw [huniv, cuniv] at key
    rw [cuniv] at hsum
    set R := ∑ T ∈ Finset.univ.erase Finset.univ, c T * b T
    set Rc := ∑ T ∈ Finset.univ.erase Finset.univ, c T
    have hR0 : 0 ≤ R := Finset.sum_nonneg (fun T _ => mul_nonneg (hcT T) (hbT T).1)
    have hR1 : R ≤ Rc := Finset.sum_le_sum (fun T _ => mul_le_of_le_one_right (hcT T) (hbT T).2)
    have ha := born_mem (output P ρ) P.effect
      ⟨ts_psd _ (fun j => (hst j).1), by rw [output, ts_trace]; exact Finset.prod_eq_one (fun j _ => (hst j).2)⟩
      P.effect_valid
    have ha' : 0 ≤ acceptance P ρ ∧ acceptance P ρ ≤ 1 := ha
    have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ -η by linarith) m
    have hRc0 : 0 ≤ Rc := le_trans hR0 hR1
    have h1 : 0 ≤ Rc * acceptance P ρ := mul_nonneg hRc0 ha'.1
    have h2 : Rc * acceptance P ρ ≤ Rc := mul_le_of_le_one_right hRc0 ha'.2
    have hq : (1 - η) ^ m = 1 - Rc := by linarith
    have hB' : 1 - (m : ℝ) * η ≤ (1 - η) ^ m := by simpa [sub_eq_add_neg, mul_neg] using hB
    rw [key, hq]
    have e3 : (1 - Rc) * acceptance P ρ + R - acceptance P ρ = R - Rc * acceptance P ρ := by ring
    rw [e3, abs_le]
    constructor <;> linarith
end LCDAux
theorem solution {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [Nonempty J] {m : ℕ} (P : Protocol I J m) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ∃ P' : Protocol I J m, P'.effect = P.effect ∧
      (∀ j ρ, IsState ρ → (P'.encoder j ρ).PosDef) ∧
      ∀ ρ, IsState ρ → |acceptance P' ρ - acceptance P ρ| ≤ m * η :=
  LCDAux.main P η hη hη1
