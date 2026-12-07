-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.theorem_2_ancilla_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T21:08:12.308153+00:00
-- url     : https://prove2.me/submissions/821eb472-09d5-4b55-9d13-451d0e495cd6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_77.hex_8f.Def_ConstOverheadCompile_Main_Gadgets
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Theorems.hex_7a.hex_29.Thm_ConstOverheadCompile_Main_Supplement_theorem_3
import Theorems.hex_65.hex_14.Thm_ConstOverheadCompile_Main_state_injection
import Theorems.hex_86.hex_99.Thm_ConstOverheadCompile_Main_proposition_16
import Theorems.hex_c0.hex_37.Thm_ConstOverheadCompile_Main_binomial_tail_eq16

open scoped Kronecker Matrix MatrixOrder ComplexOrder
open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

namespace Theorem2AncillaBoundProof

/-! ### Part 1: Shared Quantum Channel, Trace-Norm, and Gadget Infrastructure -/

private def t2_ket0Anc (a : ℕ) : Qubits a → ℂ :=
  fun z => if z = (fun _ => false) then 1 else 0

private def t2_tensorAncVec {n a m_ref : ℕ} (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
      χ (fun j => p₁.2 (Fin.natAdd n j)) * star (χ (fun j => p₂.2 (Fin.natAdd n j)))

private def t2_partialTraceAnc {n a m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ∑ j : Qubits a, σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)

private def t2_liftAncCircuit {S : Set Gate} (n : ℕ) {a : ℕ}
    (c : Circuit S a) : Circuit S (n + a) :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩⟩

private def t2_prependCircuit {S : Set Gate} {N : ℕ}
    (c : Circuit S N) (B : AdaptiveCircuit S N) : AdaptiveCircuit S N :=
  c.foldr AdaptiveCircuit.gate B

private def t2_setWire {N : ℕ} (q : Fin N) (b : Bool) (x : Qubits N) : Qubits N :=
  Function.update x q b

private def t2_traceAndSetWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
  Matrix.of fun p₁ p₂ =>
    (∑ b : Bool, σ (p₁.1, t2_setWire q b p₁.2) (p₂.1, t2_setWire q b p₂.2)) *
      v (p₁.2 q) * star (v (p₂.2 q))

private def t2_HasPureWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) : Prop :=
  t2_traceAndSetWire q v σ = σ

private def t2_unitConj {N m_ref : ℕ} (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ :=
  ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U) * σ *
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U)ᴴ

private noncomputable def t2_rotOnWire {N : ℕ} (θ : ℝ) (q : Fin N) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  embedOp (Gate.ofMatrix1 (rot θ)).mat
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)

private theorem t2_cnot_mem_cliffordT : Gate.ofMatrix2 cnot ∈ CliffordT := by
  simp [CliffordT]

private theorem t2_hadamard_mem : Gate.ofMatrix1 hadamard ∈ CliffordT := by
  simp [CliffordT]

private theorem t2_gateT_mem : Gate.ofMatrix1 gateT ∈ CliffordT := by
  simp [CliffordT]

private theorem t2_prependCircuit_maxGates {S : Set Gate} {N : ℕ}
    (c : Circuit S N) (B : AdaptiveCircuit S N) :
    (t2_prependCircuit c B).maxGates = c.size + B.maxGates := by
  induction c with
  | nil => simp [t2_prependCircuit, Circuit.size]
  | cons g cs ih =>
      simp only [t2_prependCircuit, List.foldr_cons, AdaptiveCircuit.maxGates]
      rw [← t2_prependCircuit, ih]
      simp only [Circuit.size, List.length_cons]
      omega

private theorem t2_liftAncCircuit_size {S : Set Gate} (n : ℕ) {a : ℕ} (c : Circuit S a) :
    (t2_liftAncCircuit n c).size = c.size := by
  simp [t2_liftAncCircuit, Circuit.size]

/-! ### Hermitian Trace-Norm, Trace-Distance, and CPTP Helpers -/

private lemma t2_unitary_mul_conjTranspose {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    U * Uᴴ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private lemma t2_unitary_conjTranspose_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private lemma t2_unitary_conjTranspose_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact t2_unitary_conjTranspose_mul hU

private lemma t2_trace_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (D : Matrix ι ι ℂ) :
    (U * D * Uᴴ).trace = D.trace := by
  rw [Matrix.trace_mul_cycle, t2_unitary_conjTranspose_mul hU, one_mul]

private lemma t2_hermitian_spectral {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    X = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) *
      (hX.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  conv_lhs => rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

private lemma t2_conj_diag_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (s : ι → ℂ)
    (hs : ∀ i, s i * star (s i) = 1) :
    U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ := by
  have hs_diag : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [Pi.star_apply, hs i]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * Matrix.diagonal s * Uᴴ) * (U * ((Matrix.diagonal s)ᴴ * Uᴴ))
      = U * (Matrix.diagonal s * (Uᴴ * U) * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
          rw [t2_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Uᴴ := by rw [hs_diag, Matrix.mul_one]
    _ = 1 := t2_unitary_mul_conjTranspose hU

private lemma t2_conj_diag_mul_conj_diag {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d₁ d₂ : ι → ℂ) :
    (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ) =
      U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
  calc (U * Matrix.diagonal d₁ * Uᴴ) * (U * Matrix.diagonal d₂ * Uᴴ)
      = U * (Matrix.diagonal d₁ * (Uᴴ * U) * Matrix.diagonal d₂) * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d₁ * Matrix.diagonal d₂) * Uᴴ := by
          rw [t2_unitary_conjTranspose_mul hU, Matrix.mul_one]
    _ = U * Matrix.diagonal (fun i => d₁ i * d₂ i) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]

private lemma t2_traceNorm_eq_sum_abs_eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm X = ∑ i : ι, |hX.eigenvalues i| := by
  have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  have h2 : CFC.abs X = cfc (fun r : ℝ => ‖r‖) X :=
    CFC.abs_eq_cfc_norm X (Matrix.isHermitian_iff_isSelfAdjoint.mp hX)
  have h3 : cfc (fun r : ℝ => ‖r‖) X = hX.cfc (fun r : ℝ => ‖r‖) :=
    Matrix.IsHermitian.cfc_eq hX _
  have h4 : (hX.cfc (fun r : ℝ => ‖r‖)).trace = ∑ i : ι, ((|hX.eigenvalues i| : ℝ) : ℂ) := by
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rw [t2_trace_conj_unitary hX.eigenvectorUnitary.prop, Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, Real.norm_eq_abs]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, h2, h3, h4, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma t2_traceNorm_eq_trace_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ S ∈ Matrix.unitaryGroup ι ℂ, WildeQIT.traceNorm X = (Matrix.trace (S * X)).re := by
  let s : ι → ℂ := fun i => if 0 ≤ hX.eigenvalues i then 1 else -1
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  have hS : U * Matrix.diagonal s * Uᴴ ∈ Matrix.unitaryGroup ι ℂ :=
    t2_conj_diag_unitary U hU s fun i => by dsimp [s]; split_ifs <;> simp
  refine ⟨U * Matrix.diagonal s * Uᴴ, hS, ?_⟩
  have hdiag : (fun i => s i * (hX.eigenvalues i : ℂ)) =
      (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) := by
    ext i
    dsimp [s]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; push_cast; ring
  have hSX : (U * Matrix.diagonal s * Uᴴ) * X =
      U * Matrix.diagonal (fun i => ((|hX.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rhs; rw [t2_hermitian_spectral hX]
    rw [t2_conj_diag_mul_conj_diag U hU s (fun i => (hX.eigenvalues i : ℂ)), hdiag]
  rw [hSX, t2_trace_conj_unitary hU, Matrix.trace_diagonal,
    t2_traceNorm_eq_sum_abs_eigenvalues hX, Complex.re_sum]
  simp only [Complex.ofReal_re]

private lemma t2_unitary_entry_norm_le_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ‖W i j‖ ≤ 1 := by
  have h1 : (Wᴴ * W) j j = 1 := by
    rw [t2_unitary_conjTranspose_mul hW, Matrix.one_apply_eq]
  have h2 : ∑ k : ι, ‖W k j‖ ^ 2 = 1 := by
    have h1' : (∑ k : ι, star (W k j) * W k j).re = (1 : ℂ).re := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrArg Complex.re h1
    simp only [Complex.one_re] at h1'
    rw [← h1', Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmul : star (W k j) * W k j = ((‖W k j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  have hsq : ‖W i j‖ ^ 2 ≤ 1 := by
    calc ‖W i j‖ ^ 2 ≤ ∑ k : ι, ‖W k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖W k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      _ = 1 := h2
  nlinarith [norm_nonneg (W i j)]

private lemma t2_norm_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    ‖Matrix.trace (W * X)‖ ≤ WildeQIT.traceNorm X := by
  let U : Matrix ι ι ℂ := hX.eigenvectorUnitary
  have hU : U ∈ Matrix.unitaryGroup ι ℂ := hX.eigenvectorUnitary.prop
  let W' : Matrix ι ι ℂ := Uᴴ * W * U
  have hW' : W' ∈ Matrix.unitaryGroup ι ℂ :=
    mul_mem (mul_mem (t2_unitary_conjTranspose_mem hU) hW) hU
  have htr : Matrix.trace (W * X) =
      ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
    calc Matrix.trace (W * X)
        = Matrix.trace (W * (U * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ)) := by
            conv_lhs => rw [t2_hermitian_spectral hX]
      _ = Matrix.trace ((W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᴴ * (W * U) * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace (W' * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ))) := by
            simp only [W', Matrix.mul_assoc]
      _ = ∑ i : ι, W' i i * (hX.eigenvalues i : ℂ) := by
            simp [Matrix.trace, Matrix.mul_diagonal]
  rw [htr, t2_traceNorm_eq_sum_abs_eigenvalues hX]
  calc ‖∑ i : ι, W' i i * (hX.eigenvalues i : ℂ)‖
      ≤ ∑ i : ι, ‖W' i i * (hX.eigenvalues i : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : ι, ‖W' i i‖ * |hX.eigenvalues i| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, 1 * |hX.eigenvalues i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (t2_unitary_entry_norm_le_one hW' i i) (abs_nonneg _)
    _ = ∑ i : ι, |hX.eigenvalues i| := by simp

private lemma t2_re_trace_unitary_mul_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    (Matrix.trace (W * X)).re ≤ WildeQIT.traceNorm X :=
  (Complex.re_le_norm _).trans (t2_norm_trace_unitary_mul_le hX hW)

private lemma t2_traceNorm_neg {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  simp [WildeQIT.traceNorm]

private lemma t2_traceNorm_of_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    WildeQIT.traceNorm A = A.trace.re := by
  have h1 : CFC.sqrt (Aᴴ * A) = CFC.abs A := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  unfold WildeQIT.traceNorm
  rw [h1, CFC.abs_of_nonneg A hA.nonneg]

private lemma t2_posSemidef_list_sum {ι : Type} [Fintype ι] [DecidableEq ι]
    {l : List (Matrix ι ι ℂ)} (hl : ∀ M ∈ l, M.PosSemidef) :
    l.sum.PosSemidef := by
  induction l with
  | nil => simpa using Matrix.PosSemidef.zero
  | cons M ms ih =>
      simp only [List.sum_cons]
      exact (hl M (by simp)).add (ih fun N hN => hl N (by simp [hN]))

private lemma t2_list_map_kraus_sub {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A B : Matrix ι ι ℂ) :
    (ks.map fun K => K * (A - B) * Kᴴ).sum =
      (ks.map fun K => K * A * Kᴴ).sum - (ks.map fun K => K * B * Kᴴ).sum := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [Matrix.mul_sub, Matrix.sub_mul]
      abel

private lemma t2_trace_list_map_kraus {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (A : Matrix ι ι ℂ) :
    (ks.map fun K => K * A * Kᴴ).sum.trace =
      ((ks.map fun K => Kᴴ * K).sum * A).trace := by
  induction ks with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.trace_add, Matrix.add_mul, ih]
      congr 1
      rw [Matrix.trace_mul_cycle]

private lemma t2_trace_mul_conjTranspose_self_re {κ ι : Type} [Fintype κ] [Fintype ι]
    (M : Matrix κ ι ℂ) :
    (Matrix.trace (M * Mᴴ)).re = ∑ p : κ × ι, ‖M p.1 p.2‖ ^ 2 := by
  have htr : (Matrix.trace (M * Mᴴ)).re = ∑ i : κ, ∑ j : ι, ‖M i j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hmul : M i j * star (M i j) = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  rw [htr, Fintype.sum_prod_type]

private lemma t2_frobenius_cauchy_schwarz {κ ι : Type} [Fintype κ] [Fintype ι]
    (P Q : Matrix κ ι ℂ) :
    ‖Matrix.trace (P * Qᴴ)‖ ≤
      Real.sqrt (Matrix.trace (P * Pᴴ)).re * Real.sqrt (Matrix.trace (Q * Qᴴ)).re := by
  rw [t2_trace_mul_conjTranspose_self_re P, t2_trace_mul_conjTranspose_self_re Q]
  calc ‖Matrix.trace (P * Qᴴ)‖
      = ‖∑ i : κ, ∑ j : ι, P i j * star (Q i j)‖ := by
          simp [Matrix.trace, Matrix.mul_apply]
    _ = ‖∑ p : κ × ι, P p.1 p.2 * star (Q p.1 p.2)‖ := by
          rw [Fintype.sum_prod_type]
    _ ≤ ∑ p : κ × ι, ‖P p.1 p.2 * star (Q p.1 p.2)‖ := norm_sum_le _ _
    _ = ∑ p : κ × ι, ‖P p.1 p.2‖ * ‖Q p.1 p.2‖ := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [norm_mul, norm_star]
    _ ≤ Real.sqrt (∑ p : κ × ι, ‖P p.1 p.2‖ ^ 2) *
          Real.sqrt (∑ p : κ × ι, ‖Q p.1 p.2‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _

private lemma t2_trace_unitary_mul_frobenius {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {S : Matrix κ κ ℂ} (hS : S ∈ Matrix.unitaryGroup κ ℂ) (M : Matrix κ ι ℂ) :
    (Matrix.trace ((S * M) * (S * M)ᴴ)).re = (Matrix.trace (M * Mᴴ)).re := by
  have h1 : Matrix.trace ((S * M) * (S * M)ᴴ) = Matrix.trace ((S * M)ᴴ * (S * M)) :=
    Matrix.trace_mul_comm _ _
  have h2 : (S * M)ᴴ * (S * M) = Mᴴ * M := by
    calc (S * M)ᴴ * (S * M)
        = Mᴴ * (Sᴴ * S) * M := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * M := by rw [t2_unitary_conjTranspose_mul hS, Matrix.mul_one]
  have h3 : Matrix.trace (Mᴴ * M) = Matrix.trace (M * Mᴴ) := Matrix.trace_mul_comm _ _
  rw [h1, h2, h3]

private lemma t2_normalize_psd_density {ι : Type} [Fintype ι]
    {M ρ₀ : Matrix ι ι ℂ} (hM : M.PosSemidef) (hρ₀ : WildeQIT.IsDensityOperator ρ₀) :
    0 ≤ M.trace.re ∧
      ∃ σ : Matrix ι ι ℂ, WildeQIT.IsDensityOperator σ ∧ M = (M.trace.re : ℂ) • σ := by
  have htr_nonneg : 0 ≤ M.trace := hM.trace_nonneg
  have hre_nonneg : 0 ≤ M.trace.re := (Complex.nonneg_iff.mp htr_nonneg).1
  have him_zero : M.trace.im = 0 := (Complex.nonneg_iff.mp htr_nonneg).2.symm
  have htr_coe : (M.trace.re : ℂ) = M.trace := Complex.ext rfl him_zero.symm
  refine ⟨hre_nonneg, ?_⟩
  by_cases hp : M.trace.re = 0
  · refine ⟨ρ₀, hρ₀, ?_⟩
    have htr0 : M.trace = 0 := by rw [← htr_coe, hp]; simp
    have hM0 : M = 0 := hM.trace_eq_zero_iff.mp htr0
    rw [hp]
    simp [hM0]
  · refine ⟨((M.trace.re⁻¹ : ℝ) : ℂ) • M, ?_, ?_⟩
    · refine ⟨hM.smul (Complex.nonneg_iff.mpr ⟨by simpa using inv_nonneg.mpr hre_nonneg, by simp⟩), ?_⟩
      rw [Matrix.trace_smul, smul_eq_mul, ← htr_coe]
      norm_cast
      exact inv_mul_cancel₀ hp
    · rw [smul_smul]
      have hmul : (M.trace.re : ℂ) * ((M.trace.re⁻¹ : ℝ) : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ hp
      rw [hmul, one_smul]

private theorem t2_traceDist_self {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) :
    WildeQIT.traceDist A A = 0 := by
  simp [WildeQIT.traceDist, WildeQIT.traceNorm]

private theorem t2_traceNorm_add_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {X Y : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    WildeQIT.traceNorm (X + Y) ≤ WildeQIT.traceNorm X + WildeQIT.traceNorm Y := by
  obtain ⟨S, hS, hnorm⟩ := t2_traceNorm_eq_trace_unitary (hX.add hY)
  rw [hnorm, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact add_le_add (t2_re_trace_unitary_mul_le hX hS) (t2_re_trace_unitary_mul_le hY hS)

private theorem t2_traceDist_triangle {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B C : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    WildeQIT.traceDist A C ≤ WildeQIT.traceDist A B + WildeQIT.traceDist B C := by
  unfold WildeQIT.traceDist
  have hsub : A - C = (A - B) + (B - C) := by abel
  rw [hsub]
  exact t2_traceNorm_add_le (hA.sub hB) (hB.sub hC)

private theorem t2_traceNorm_smul_of_nonneg {ι : Type} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((c : ℂ) • X) = c * WildeQIT.traceNorm X := by
  have hcX : ((c : ℂ) • X).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]
  apply le_antisymm
  · obtain ⟨S, hS, hnorm⟩ := t2_traceNorm_eq_trace_unitary hcX
    rw [hnorm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (t2_re_trace_unitary_mul_le hX hS) hc
  · obtain ⟨S, hS, hnorm⟩ := t2_traceNorm_eq_trace_unitary hX
    rw [hnorm]
    calc c * (Matrix.trace (S * X)).re
        = (Matrix.trace (S * ((c : ℂ) • X))).re := by
            rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      _ ≤ WildeQIT.traceNorm ((c : ℂ) • X) := t2_re_trace_unitary_mul_le hcX hS

private theorem t2_isDensityOperator_conj_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ U : Matrix ι ι ℂ} (hρ : WildeQIT.IsDensityOperator ρ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    WildeQIT.IsDensityOperator (U * ρ * Uᴴ) := by
  refine ⟨hρ.1.mul_mul_conjTranspose_same U, ?_⟩
  rw [t2_trace_conj_unitary hU, hρ.2]

private theorem t2_cptp_traceNorm_le_rect {κ ι : Type} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix κ ι ℂ)) (hks : (ks.map fun K => Kᴴ * K).sum = 1)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((ks.map fun K => K * X * Kᴴ).sum) ≤ WildeQIT.traceNorm X := by
  have hXsa : IsSelfAdjoint X := Matrix.isHermitian_iff_isSelfAdjoint.mp hX
  let Xp : Matrix ι ι ℂ := X⁺
  let Xm : Matrix ι ι ℂ := X⁻
  have hXp : Xp.PosSemidef := Matrix.LE.le.posSemidef (CFC.posPart_nonneg X)
  have hXm : Xm.PosSemidef := Matrix.LE.le.posSemidef (CFC.negPart_nonneg X)
  have hsub : Xp - Xm = X := CFC.posPart_sub_negPart X hXsa
  have hadd : Xp + Xm = CFC.abs X := CFC.posPart_add_negPart X hXsa
  let Yp : Matrix κ κ ℂ := (ks.map fun K => K * Xp * Kᴴ).sum
  let Ym : Matrix κ κ ℂ := (ks.map fun K => K * Xm * Kᴴ).sum
  have hYp : Yp.PosSemidef := t2_posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXp.mul_mul_conjTranspose_same K
  have hYm : Ym.PosSemidef := t2_posSemidef_list_sum fun M hM => by
    rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hXm.mul_mul_conjTranspose_same K
  have hsum : (ks.map fun K => K * X * Kᴴ).sum = Yp + (-Ym) := by
    rw [← hsub, t2_list_map_kraus_sub, sub_eq_add_neg]
  have htr_p : Yp.trace = Xp.trace := by
    dsimp [Yp]
    rw [t2_trace_list_map_kraus, hks, one_mul]
  have htr_m : Ym.trace = Xm.trace := by
    dsimp [Ym]
    rw [t2_trace_list_map_kraus, hks, one_mul]
  have hX_norm : WildeQIT.traceNorm X = Xp.trace.re + Xm.trace.re := by
    have h1 : CFC.sqrt (Xᴴ * X) = CFC.abs X := by
      rw [← Matrix.star_eq_conjTranspose]
      rfl
    unfold WildeQIT.traceNorm
    rw [h1, ← hadd, Matrix.trace_add, Complex.add_re]
  rw [hsum]
  calc WildeQIT.traceNorm (Yp + -Ym)
      ≤ WildeQIT.traceNorm Yp + WildeQIT.traceNorm (-Ym) :=
          t2_traceNorm_add_le hYp.isHermitian hYm.isHermitian.neg
    _ = WildeQIT.traceNorm Yp + WildeQIT.traceNorm Ym := by
          rw [t2_traceNorm_neg]
    _ = Yp.trace.re + Ym.trace.re := by
          rw [t2_traceNorm_of_posSemidef hYp, t2_traceNorm_of_posSemidef hYm]
    _ = Xp.trace.re + Xm.trace.re := by rw [htr_p, htr_m]
    _ = WildeQIT.traceNorm X := hX_norm.symm

private theorem t2_cptp_traceNorm_le {ι : Type} [Fintype ι] [DecidableEq ι]
    (ks : List (Matrix ι ι ℂ)) (hks : (ks.map fun K => Kᴴ * K).sum = 1)
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    WildeQIT.traceNorm ((ks.map fun K => K * X * Kᴴ).sum) ≤ WildeQIT.traceNorm X :=
  t2_cptp_traceNorm_le_rect ks hks hX

private theorem t2_proj_decomp_density {m n : ℕ} (q : Fin n)
    {ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    ∃ (pf pt : ℝ)
      (ρf ρt : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ),
      0 ≤ pf ∧ 0 ≤ pt ∧ pf + pt = 1 ∧
      WildeQIT.IsDensityOperator ρf ∧ WildeQIT.IsDensityOperator ρt ∧
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false)ᴴ =
        (pf : ℂ) • ρf ∧
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true) * ρ *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true)ᴴ =
        (pt : ℂ) • ρt := by
  let Pf := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false
  let Pt := (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true
  let Mf := Pf * ρ * Pfᴴ
  let Mt := Pt * ρ * Ptᴴ
  have hMf : Mf.PosSemidef := hρ.1.mul_mul_conjTranspose_same Pf
  have hMt : Mt.PosSemidef := hρ.1.mul_mul_conjTranspose_same Pt
  obtain ⟨hpf, ρf, hρf, hMf_eq⟩ := t2_normalize_psd_density hMf hρ
  obtain ⟨hpt, ρt, hρt, hMt_eq⟩ := t2_normalize_psd_density hMt hρ
  have hproj_herm : ∀ b : Bool,
      (AdaptiveCircuit.proj q b)ᴴ = AdaptiveCircuit.proj q b := by
    intro b
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_conjTranspose]
    congr 1; ext x
    by_cases h : x q = b <;> simp [h]
  have hproj_idem : ∀ b : Bool,
      AdaptiveCircuit.proj q b * AdaptiveCircuit.proj q b = AdaptiveCircuit.proj q b := by
    intro b
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext x
    by_cases h : x q = b <;> simp [h]
  have hproj_sum : AdaptiveCircuit.proj q false + AdaptiveCircuit.proj q true = 1 := by
    unfold AdaptiveCircuit.proj
    rw [Matrix.diagonal_add, ← Matrix.diagonal_one]
    congr 1; ext x
    cases x q <;> simp
  have hPf_sq : Pfᴴ * Pf = Pf := by
    dsimp [Pf]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hproj_herm,
      ← Matrix.mul_kronecker_mul, one_mul, hproj_idem]
  have hPt_sq : Ptᴴ * Pt = Pt := by
    dsimp [Pt]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hproj_herm,
      ← Matrix.mul_kronecker_mul, one_mul, hproj_idem]
  have hsum_id : Pfᴴ * Pf + Ptᴴ * Pt = 1 := by
    rw [hPf_sq, hPt_sq]
    dsimp [Pf, Pt]
    rw [← Matrix.kronecker_add, hproj_sum, Matrix.one_kronecker_one]
  have htr_sum : Mf.trace.re + Mt.trace.re = 1 := by
    have htrC : Mf.trace + Mt.trace = 1 := by
      dsimp [Mf, Mt]
      rw [Matrix.trace_mul_cycle Pf ρ Pfᴴ, Matrix.trace_mul_cycle Pt ρ Ptᴴ,
        ← Matrix.trace_add, ← Matrix.add_mul, hsum_id, one_mul, hρ.2]
    simpa [Complex.add_re] using congrArg Complex.re htrC
  exact ⟨Mf.trace.re, Mt.trace.re, ρf, ρt, hpf, hpt, htr_sum, hρf, hρt, hMf_eq, hMt_eq⟩

private theorem t2_traceDist_density_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ₁ σ₂ : Matrix ι ι ℂ}
    (hσ₁ : WildeQIT.IsDensityOperator σ₁) (hσ₂ : WildeQIT.IsDensityOperator σ₂) :
    WildeQIT.traceDist σ₁ σ₂ ≤ 2 := by
  unfold WildeQIT.traceDist
  rw [sub_eq_add_neg]
  calc WildeQIT.traceNorm (σ₁ + -σ₂)
      ≤ WildeQIT.traceNorm σ₁ + WildeQIT.traceNorm (-σ₂) :=
          t2_traceNorm_add_le hσ₁.1.isHermitian hσ₂.1.isHermitian.neg
    _ = WildeQIT.traceNorm σ₁ + WildeQIT.traceNorm σ₂ := by
          rw [t2_traceNorm_neg]
    _ = σ₁.trace.re + σ₂.trace.re := by
          rw [t2_traceNorm_of_posSemidef hσ₁.1, t2_traceNorm_of_posSemidef hσ₂.1]
    _ = 1 + 1 := by rw [hσ₁.2, hσ₂.2, Complex.one_re]
    _ = 2 := by norm_num

/-! ### Gates, Unitarity, and Circuit Lifting Helpers -/

private theorem t2_ofMatrix1_isUnitary {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    (Gate.ofMatrix1 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix1]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 1 ≃ Bool :=
    { toFun := fun b => b 0
      invFun := fun b _ => b
      left_inv := fun b => funext fun i => by rw [Fin.eq_zero i]
      right_inv := fun _ => rfl }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

private theorem t2_ofMatrix2_isUnitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Bool × Bool) ℂ) :
    (Gate.ofMatrix2 M).IsUnitary := by
  dsimp [Gate.IsUnitary, Gate.ofMatrix2]
  rw [Matrix.mem_unitaryGroup_iff]
  rw [Matrix.mem_unitaryGroup_iff] at hM
  change M * Mᴴ = 1 at hM
  let e : Qubits 2 ≃ Bool × Bool :=
    { toFun := fun b => (b 0, b 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun b => funext fun i => by fin_cases i <;> rfl
      right_inv := fun p => by simp }
  change (M.submatrix e e) * (M.submatrix e e)ᴴ = 1
  have hsub : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := rfl
  rw [hsub, Matrix.submatrix_mul_equiv M Mᴴ e e e, hM, Matrix.submatrix_one_equiv]

private theorem t2_hadamard_mem_unitary : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change hadamard * hadamardᴴ = 1
  have hH : hadamardᴴ = hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hadamard, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  rw [hH, hadamard_mul_self]

private theorem t2_gateT_mem_unitary : gateT ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change gateT * gateTᴴ = 1
  have hT : gateTᴴ = Matrix.diagonal (fun a => if a then star (Complex.exp (Complex.I * Real.pi / 4)) else 1) := by
    ext x y
    simp only [gateT, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hT, gateT, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      have harg : Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

private theorem t2_cnot_mem_unitary : cnot ∈ Matrix.unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cnot * cnotᴴ = 1
  have hC : cnotᴴ = cnot := by
    ext p q
    simp only [cnot, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hpq : p.1 = q.1 ∧ p.2 = xor q.2 q.1
    · have hqp : q.1 = p.1 ∧ q.2 = xor p.2 p.1 := by
        refine ⟨hpq.1.symm, ?_⟩
        rw [hpq.1, hpq.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_pos hpq, if_pos hqp, star_one]
    · have hqp : ¬ (q.1 = p.1 ∧ q.2 = xor p.2 p.1) := by
        intro h
        apply hpq
        refine ⟨h.1.symm, ?_⟩
        rw [h.1, h.2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [if_neg hpq, if_neg hqp, star_zero]
  rw [hC]
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [cnot, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> norm_num

private theorem t2_rot_mem_unitary (θ : ℝ) : rot θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change rot θ * (rot θ)ᴴ = 1
  have hdiag : (rot θ)ᴴ = Matrix.diagonal (fun x => if x then star (Complex.exp ((θ : ℂ) * Complex.I)) else 1) := by
    ext x y
    simp only [rot, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp; split_ifs <;> simp
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  rw [hdiag, rot, Matrix.diagonal_mul_diagonal]
  ext a b
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h
    simp only [↓reduceIte]
    cases a
    · simp
    · simp only [↓reduceIte, Complex.star_def]
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, ← Complex.sq_norm,
        Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  · simp [h]

private theorem t2_cliffordT_isUnitary : ∀ g ∈ CliffordT, g.IsUnitary := by
  intro g hg
  rcases hg with rfl | rfl | rfl
  · exact t2_ofMatrix1_isUnitary t2_hadamard_mem_unitary
  · exact t2_ofMatrix1_isUnitary t2_gateT_mem_unitary
  · exact t2_ofMatrix2_isUnitary t2_cnot_mem_unitary

private theorem t2_dyadicGates_isUnitary : ∀ g ∈ dyadicGates, g.IsUnitary := by
  rintro g (hg | ⟨j, _, rfl⟩)
  · exact t2_cliffordT_isUnitary g hg
  · exact t2_ofMatrix1_isUnitary (t2_rot_mem_unitary _)

private theorem t2_embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (u : Fin k ↪ Fin m) (w : Fin m ↪ Fin n) :
    embedOp (embedOp M u) w = embedOp M (u.trans w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases hR : ∀ a : Fin n, a ∉ Set.range (u.trans w) → y a = z a
  · rw [if_pos hR]
    have hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a := by
      intro a ha
      apply hR a
      rintro ⟨c, hc⟩
      exact ha ⟨u c, hc⟩
    have hu : ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b) := by
      intro b hb
      apply hR (w b)
      rintro ⟨c, hc⟩
      exact hb ⟨c, w.injective hc⟩
    rw [if_pos hw]
    change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
      then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = _
    rw [if_pos hu]
  · rw [if_neg hR]
    simp only [not_forall] at hR
    rcases hR with ⟨a, ha, hne⟩
    by_cases haw : a ∈ Set.range w
    · rcases haw with ⟨b, rfl⟩
      have hbu : b ∉ Set.range u := by
        rintro ⟨c, rfl⟩
        exact ha ⟨c, rfl⟩
      by_cases hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a
      · rw [if_pos hw]
        change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
          then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = 0
        rw [if_neg (fun hu => hne (hu b hbu))]
      · rw [if_neg hw]
    · rw [if_neg (fun hw => hne (hw a haw))]

private theorem t2_embedOp_mul {m n : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    have hsum : (∑ x : Qubits n,
        (if ∀ a : Fin n, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0)) =
        ∑ x : Qubits n,
          if ∀ a : Fin n, a ∉ Set.range w → y a = x a then
            A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun a ha =>
          (hyx a ha).symm.trans (hyz a ha)
        rw [if_pos hyx, if_pos hxz, if_pos hyx]
      · rw [if_neg hyx, zero_mul, if_neg hyx]
    rw [hsum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => x ∘ w)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨b, rfl⟩
          exact congrFun h b
        · exact (hx₁ a ha).symm.trans (hx₂ a ha))
      (fun x' _ => by
        refine ⟨fun a => if h : ∃ b : Fin m, w b = a then x' (Classical.choose h) else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have hnot : ¬ ∃ b : Fin m, w b = a := by simpa [Set.mem_range] using ha
          simp [hnot]
        · funext b
          have h : ∃ b' : Fin m, w b' = w b := ⟨b, rfl⟩
          simp only [Function.comp_apply, h, ↓reduceDIte]
          exact congrArg x' (w.injective (Classical.choose_spec h)))
      (fun _ _ => rfl)
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hxz : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun hxz =>
        hyz (fun a ha => (hyx a ha).trans (hxz a ha))
      rw [if_neg hxz, mul_zero]
    · rw [if_neg hyx, zero_mul]

private theorem t2_embedOp_conjTranspose {m n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp Mᴴ w = (embedOp M w)ᴴ := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ a : Fin n, a ∉ Set.range w → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range w → z a = y a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private theorem t2_embedOp_isUnitary {m n : ℕ} {M : Matrix (Qubits m) (Qubits m) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits m) ℂ) (w : Fin m ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change M * Mᴴ = 1 at hM
  change embedOp M w * (embedOp M w)ᴴ = 1
  rw [← t2_embedOp_conjTranspose, ← t2_embedOp_mul, hM, embedOp_one]

private theorem t2_embedOp_of_gate_eq {n : ℕ} {g₁ g₂ : Gate} (h : g₁ = g₂)
    (w₁ : Fin g₁.arity ↪ Fin n) (w₂ : Fin g₂.arity ↪ Fin n)
    (hw : ∀ i : Fin g₂.arity, w₁ (i.cast (congrArg Gate.arity h).symm) = w₂ i) :
    embedOp g₁.mat w₁ = embedOp g₂.mat w₂ := by
  subst h
  have : w₁ = w₂ := DFunLike.ext w₁ w₂ hw
  subst this
  rfl

private theorem t2_unitary_nil {S : Set Gate} {n : ℕ} :
    Circuit.unitary ([] : Circuit S n) = 1 := rfl

private theorem t2_unitary_cons {S : Set Gate} {n : ℕ} (g : GateApp S n) (cs : Circuit S n) :
    Circuit.unitary (g :: cs) = Circuit.unitary cs * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

private theorem t2_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    Circuit.unitary (c₁ ++ c₂) = Circuit.unitary c₂ * Circuit.unitary c₁ := by
  induction c₁ with
  | nil => simp [t2_unitary_nil]
  | cons g gs ih =>
      rw [List.cons_append, t2_unitary_cons, ih, t2_unitary_cons, Matrix.mul_assoc]

private theorem t2_unitary_replicate {S : Set Gate} {n : ℕ} (k : ℕ) (g : GateApp S n) :
    Circuit.unitary (List.replicate k g) = (embedOp g.gate.mat g.wires) ^ k := by
  induction k with
  | zero => simp [Circuit.unitary]
  | succ k ih =>
      rw [List.replicate_succ, t2_unitary_cons, ih, pow_succ]

private theorem t2_circuit_unitary_mem_unitary {S : Set Gate}
    (hS : ∀ g ∈ S, g.IsUnitary) {n : ℕ} (c : Circuit S n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil => rw [t2_unitary_nil]; exact one_mem _
  | cons g cs ih =>
      rw [t2_unitary_cons]
      exact mul_mem ih (t2_embedOp_isUnitary (hS g.gate g.mem) g.wires)

private theorem t2_liftCircuit_unitary {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) :
    Circuit.unitary (c.map fun g => (⟨g.gate, g.mem, g.wires.trans w⟩ : GateApp S n)) =
      embedOp c.unitary w := by
  induction c with
  | nil => simp [t2_unitary_nil, embedOp_one]
  | cons g cs ih =>
      rw [List.map_cons, t2_unitary_cons, ih]
      change embedOp (Circuit.unitary cs) w * embedOp g.gate.mat (g.wires.trans w) = _
      rw [← t2_embedOp_trans, ← t2_embedOp_mul, t2_unitary_cons]

private theorem t2_liftAncCircuit_unitary {S : Set Gate} (n : ℕ) {a : ℕ}
    (c : Circuit S a) :
    (t2_liftAncCircuit n c).unitary =
      embedOp c.unitary ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ :=
  t2_liftCircuit_unitary ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩ c

private theorem t2_foldr_gate_krausList {S : Set Gate} {n : ℕ}
    (cs : Circuit S n) (k : AdaptiveCircuit S n) :
    (cs.foldr AdaptiveCircuit.gate k).krausList =
      k.krausList.map (fun K => K * cs.unitary) := by
  induction cs with
  | nil =>
      rw [List.foldr_nil, t2_unitary_nil]
      simp
  | cons g gs ih =>
      simp only [List.foldr_cons, AdaptiveCircuit.krausList, ih, List.map_map]
      refine List.map_congr_left (fun K _ => ?_)
      dsimp only [Function.comp_apply]
      rw [t2_unitary_cons, Matrix.mul_assoc]

/-! ### Channel & Partial Trace Helpers -/

private theorem t2_isHermitian_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (M : Matrix ι ι ℂ) :
    (M * X * Mᴴ).IsHermitian := by
  change (M * X * Mᴴ)ᴴ = M * X * Mᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

private theorem t2_isHermitian_list_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (hl : ∀ A ∈ l, A.IsHermitian) :
    l.sum.IsHermitian := by
  induction l with
  | nil =>
      change (0 : Matrix ι ι ℂ)ᴴ = 0
      exact Matrix.conjTranspose_zero
  | cons a as ih =>
      simp only [List.sum_cons]
      exact (hl a List.mem_cons_self).add (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private theorem t2_channelRef_isHermitian {S : Set Gate} {N m_ref : ℕ}
    (B : AdaptiveCircuit S N)
    {X : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ} (hX : X.IsHermitian) :
    (B.channelRef m_ref X).IsHermitian := by
  dsimp only [AdaptiveCircuit.channelRef]
  refine t2_isHermitian_list_sum _ ?_
  intro A hA
  rw [List.mem_map] at hA
  rcases hA with ⟨K, _, rfl⟩
  exact t2_isHermitian_conj hX _

private theorem t2_proj_conjTranspose {n : ℕ} (q : Fin n) (b : Bool) :
    (AdaptiveCircuit.proj q b)ᴴ = AdaptiveCircuit.proj q b := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private theorem t2_proj_mul_self {n : ℕ} (q : Fin n) (b : Bool) :
    AdaptiveCircuit.proj q b * AdaptiveCircuit.proj q b = AdaptiveCircuit.proj q b := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem t2_proj_add {n : ℕ} (q : Fin n) :
    AdaptiveCircuit.proj q false + AdaptiveCircuit.proj q true = 1 := by
  ext y z
  simp only [AdaptiveCircuit.proj, Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : y = z
  · subst h; cases y q <;> simp
  · simp [h]

private theorem t2_list_sum_map_mul_left_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (l : List (Matrix ι ι ℂ)) (A B : Matrix ι ι ℂ) :
    (l.map fun K => A * K * B).sum = A * l.sum * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Matrix.mul_add, Matrix.add_mul]

private theorem t2_krausList_sum_conj_mul {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) :
    (B.krausList.map fun K => Kᴴ * K).sum = 1 := by
  induction B with
  | done => simp [AdaptiveCircuit.krausList]
  | gate g k ih =>
      have hU : embedOp g.gate.mat g.wires ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
        t2_embedOp_isUnitary (hS g.gate g.mem) g.wires
      rw [Matrix.mem_unitaryGroup_iff'] at hU
      change (embedOp g.gate.mat g.wires)ᴴ * embedOp g.gate.mat g.wires = 1 at hU
      simp only [AdaptiveCircuit.krausList, List.map_map]
      have hcongr : (k.krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * embedOp g.gate.mat g.wires)) =
          ((k.krausList.map fun x => xᴴ * x).map fun K =>
            (embedOp g.gate.mat g.wires)ᴴ * K * embedOp g.gate.mat g.wires) := by
        rw [List.map_map]
        refine List.map_congr_left (fun x _ => ?_)
        simp only [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hcongr, t2_list_sum_map_mul_left_right, ih, Matrix.mul_one, hU]
  | measure q k ih =>
      simp only [AdaptiveCircuit.krausList, List.map_append, List.sum_append, List.map_map]
      have hbranch : ∀ b : Bool,
          ((k b).krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * AdaptiveCircuit.proj q b)).sum =
            AdaptiveCircuit.proj q b := by
        intro b
        have hcongr : ((k b).krausList.map ((fun K => Kᴴ * K) ∘ fun K => K * AdaptiveCircuit.proj q b)) =
            (((k b).krausList.map fun x => xᴴ * x).map fun K =>
              (AdaptiveCircuit.proj q b)ᴴ * K * AdaptiveCircuit.proj q b) := by
          rw [List.map_map]
          refine List.map_congr_left (fun x _ => ?_)
          simp only [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        rw [hcongr, t2_list_sum_map_mul_left_right, ih b, Matrix.mul_one,
          t2_proj_conjTranspose, t2_proj_mul_self]
      rw [hbranch false, hbranch true, t2_proj_add]

private theorem t2_list_sum_kronecker_one_left {m n : ℕ}
    (l : List (Matrix (Qubits n) (Qubits n) ℂ)) :
    (l.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).sum =
      (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, Matrix.kronecker_add]

private theorem t2_channelRef_kraus_sum_one {S : Set Gate} {n : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n) (m : ℕ) :
    ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
      fun K => Kᴴ * K).sum = 1 := by
  have h1 : ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
      fun K => Kᴴ * K) =
      ((B.krausList.map fun K => Kᴴ * K).map
        fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left (fun K _ => ?_)
    simp only [Function.comp_apply]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul]
  rw [h1, t2_list_sum_kronecker_one_left, t2_krausList_sum_conj_mul hS B, Matrix.one_kronecker_one]

private theorem t2_channelRef_sub {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (A C : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m A - B.channelRef m C = B.channelRef m (A - C) := by
  dsimp only [AdaptiveCircuit.channelRef]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons]
      have ih' : (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * A *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum -
          (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * C *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum =
          (ks.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * (A - C) *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum := ih
      rw [Matrix.mul_sub, Matrix.sub_mul, ← ih']
      abel

private theorem t2_channelRef_cptp_traceDist_le {S : Set Gate}
    (hS : ∀ g ∈ S, g.IsUnitary) {n m : ℕ} (B : AdaptiveCircuit S n)
    {ρ₁ ρ₂ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ₁ : ρ₁.IsHermitian) (hρ₂ : ρ₂.IsHermitian) :
    WildeQIT.traceDist (B.channelRef m ρ₁) (B.channelRef m ρ₂) ≤ WildeQIT.traceDist ρ₁ ρ₂ := by
  unfold WildeQIT.traceDist
  rw [t2_channelRef_sub]
  dsimp only [AdaptiveCircuit.channelRef]
  have hmap : (B.krausList.map fun K =>
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * (ρ₁ - ρ₂) *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ) =
      ((B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K).map
        fun K => K * (ρ₁ - ρ₂) * Kᴴ) := by
    rw [List.map_map]; rfl
  rw [hmap]
  exact t2_cptp_traceNorm_le
    (B.krausList.map fun K => (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)
    (t2_channelRef_kraus_sum_one hS B m) (hρ₁.sub hρ₂)

private def t2_appendEquiv (n a : ℕ) : Qubits n × Qubits a ≃ Qubits (n + a) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i => z (Fin.castAdd a i), fun j => z (Fin.natAdd n j))
  left_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv z := by
    funext k
    induction k using Fin.addCases with
    | left i => simp [Fin.append_left]
    | right j => simp [Fin.append_right]

private theorem t2_kron_one_mul_conj_entry {m_ref n₁ n₂ : ℕ}
    (M : Matrix (Qubits n₁) (Qubits n₂) ℂ)
    (T : Matrix (Fin m_ref × Qubits n₂) (Fin m_ref × Qubits n₂) ℂ)
    (i₁ i₂ : Fin m_ref) (y₁ y₂ : Qubits n₁) :
    (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ M) * T *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ M)ᴴ) (i₁, y₁) (i₂, y₂) =
      ∑ z : Qubits n₂, ∑ w : Qubits n₂,
        M y₁ z * T (i₁, z) (i₂, w) * star (M y₂ w) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have h1 : ∀ w : Qubits n₂,
      (∑ r : Fin m_ref, ∑ z : Qubits n₂,
          (if i₁ = r then (1 : ℂ) else 0) * M y₁ z * T (r, z) (i₂, w)) =
        ∑ z : Qubits n₂, M y₁ z * T (i₁, z) (i₂, w) := by
    intro w
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro r _ hr; simp [hr.symm]
    · intro hi; exact absurd (Finset.mem_univ i₁) hi
  have h2 : (∑ s : Fin m_ref, ∑ w : Qubits n₂,
      (∑ r : Fin m_ref, ∑ z : Qubits n₂,
        (if i₁ = r then (1 : ℂ) else 0) * M y₁ z * T (r, z) (s, w)) *
      star ((if i₂ = s then (1 : ℂ) else 0) * M y₂ w)) =
      ∑ w : Qubits n₂, (∑ z : Qubits n₂, M y₁ z * T (i₁, z) (i₂, w)) * star (M y₂ w) := by
    rw [Finset.sum_eq_single i₂]
    · refine Finset.sum_congr rfl fun w _ => ?_
      simp only [↓reduceIte, one_mul]
      congr 1
      rw [Finset.sum_eq_single i₁]
      · simp
      · intro r _ hr; simp [hr.symm]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · intro s _ hs; simp [hs.symm]
    · intro hi; exact absurd (Finset.mem_univ i₂) hi
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]

private theorem t2_partialTraceAnc_zero {n a m_ref : ℕ} :
    t2_partialTraceAnc (0 : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) = 0 := by
  ext p₁ p₂
  simp [t2_partialTraceAnc]

private theorem t2_partialTraceAnc_add {n a m_ref : ℕ}
    (X Y : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc (X + Y) = t2_partialTraceAnc X + t2_partialTraceAnc Y := by
  ext p₁ p₂
  simp [t2_partialTraceAnc, Finset.sum_add_distrib]

private theorem t2_partialTraceAnc_sub {n a m_ref : ℕ}
    (X Y : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc (X - Y) = t2_partialTraceAnc X - t2_partialTraceAnc Y := by
  ext p₁ p₂
  simp [t2_partialTraceAnc, Finset.sum_sub_distrib]

private theorem t2_partialTraceAnc_smul {n a m_ref : ℕ} (c : ℂ)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc (c • σ) = c • t2_partialTraceAnc σ := by
  ext p₁ p₂
  simp [t2_partialTraceAnc, Finset.mul_sum]

private theorem t2_partialTraceAnc_list_sum {n a m_ref : ℕ}
    (l : List (Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ)) :
    t2_partialTraceAnc l.sum = (l.map t2_partialTraceAnc).sum := by
  induction l with
  | nil => exact t2_partialTraceAnc_zero
  | cons X xs ih =>
      simp only [List.sum_cons, List.map_cons, t2_partialTraceAnc_add, ih]

private theorem t2_isHermitian_partialTraceAnc {n a m_ref : ℕ}
    {X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hX : X.IsHermitian) :
    (t2_partialTraceAnc X).IsHermitian := by
  ext p₁ p₂
  simp only [Matrix.conjTranspose_apply, t2_partialTraceAnc, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : star (X (p₂.1, Fin.append p₂.2 j) (p₁.1, Fin.append p₁.2 j)) =
      Xᴴ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j) := rfl
  rw [hij, hX.eq]

private theorem t2_partialTraceAnc_kron_term {n a m_ref : ℕ}
    (K : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    t2_partialTraceAnc
        (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          t2_tensorAncVec (t2_ket0Anc a) ρ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) =
      ∑ j : Qubits a,
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ AdaptiveCircuit.ancillaCompress K j) * ρ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ AdaptiveCircuit.ancillaCompress K j)ᴴ := by
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [t2_partialTraceAnc, Matrix.of_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [t2_kron_one_mul_conj_entry K (t2_tensorAncVec (t2_ket0Anc a) ρ)
        i₁ i₂ (Fin.append x₁ j) (Fin.append x₂ j),
      t2_kron_one_mul_conj_entry (AdaptiveCircuit.ancillaCompress K j) ρ i₁ i₂ x₁ x₂]
  rw [← Fintype.sum_equiv (t2_appendEquiv n a) (fun p =>
    ∑ w : Qubits (n + a),
      K (Fin.append x₁ j) (Fin.append p.1 p.2) *
        t2_tensorAncVec (t2_ket0Anc a) ρ (i₁, Fin.append p.1 p.2) (i₂, w) *
        star (K (Fin.append x₂ j) w)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hket : ∀ (x : Qubits n) (z : Qubits a),
      (t2_ket0Anc a) (fun k => Fin.append x z (Fin.natAdd n k)) =
        if z = (fun _ => false) then 1 else 0 := by
    intro x z
    simp [t2_ket0Anc, Fin.append_right]
  have hinner : ∀ x : Qubits n,
      (∑ z : Qubits a, ∑ w : Qubits (n + a),
        K (Fin.append x₁ j) (Fin.append x z) *
          t2_tensorAncVec (t2_ket0Anc a) ρ (i₁, Fin.append x z) (i₂, w) *
          star (K (Fin.append x₂ j) w)) =
        ∑ w : Qubits (n + a),
          K (Fin.append x₁ j) (Fin.append x (fun _ => false)) *
            t2_tensorAncVec (t2_ket0Anc a) ρ
              (i₁, Fin.append x (fun _ => false)) (i₂, w) *
            star (K (Fin.append x₂ j) w) := by
    intro x
    rw [Finset.sum_eq_single (fun _ => false)]
    · intro z _ hz
      refine Finset.sum_eq_zero fun w _ => ?_
      simp only [t2_tensorAncVec, Matrix.of_apply, hket x z, if_neg hz, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Fintype.sum_equiv (t2_appendEquiv n a) (fun p =>
    K (Fin.append x₁ j) (Fin.append x (fun _ => false)) *
      t2_tensorAncVec (t2_ket0Anc a) ρ
        (i₁, Fin.append x (fun _ => false)) (i₂, Fin.append p.1 p.2) *
      star (K (Fin.append x₂ j) (Fin.append p.1 p.2))) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [t2_tensorAncVec, t2_ket0Anc, AdaptiveCircuit.ancillaCompress,
      Fin.append_left, Fin.append_right]
  · intro w _ hw
    simp [t2_tensorAncVec, t2_ket0Anc, Fin.append_right, hw]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem t2_dataChannelRef_eq {S : Set Gate} {n a : ℕ}
    (B : AdaptiveCircuit S (n + a)) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    B.dataChannelRef m_ref ρ =
      t2_partialTraceAnc (B.channelRef m_ref (t2_tensorAncVec (t2_ket0Anc a) ρ)) := by
  dsimp only [AdaptiveCircuit.dataChannelRef, AdaptiveCircuit.channelRef]
  rw [t2_partialTraceAnc_list_sum, List.map_map]
  induction B.krausList with
  | nil => simp
  | cons K ks ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ← ih]
      congr 1
      exact (t2_partialTraceAnc_kron_term K ρ).symm

private theorem t2_kron_embedAnc_tensorAncVec {n a m_ref : ℕ}
    (U : Matrix (Qubits a) (Qubits a) ℂ) (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        embedOp U ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩) *
      t2_tensorAncVec χ ρ *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        embedOp U ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩)ᴴ =
      t2_tensorAncVec (U.mulVec χ) ρ := by
  let emb : Fin a ↪ Fin (n + a) := ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩
  have hemb_range : ∀ k : Fin (n + a),
      k ∉ Set.range emb ↔ ∃ i : Fin n, Fin.castAdd a i = k := by
    intro k
    constructor
    · intro hk
      induction k using Fin.addCases with
      | left i => exact ⟨i, rfl⟩
      | right j => exact absurd ⟨j, rfl⟩ hk
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      have hlt : (i : ℕ) < n := i.isLt
      have heq : n + (j : ℕ) = (i : ℕ) := by
        simpa [emb, Fin.val_natAdd, Fin.val_castAdd] using congrArg Fin.val hj
      omega
  have hemb_append : ∀ (y : Qubits (n + a)) (x : Qubits n) (u : Qubits a),
      embedOp U emb y (Fin.append x u) =
        if (fun i => y (Fin.castAdd a i)) = x then U (fun j => y (Fin.natAdd n j)) u else 0 := by
    intro y x u
    simp only [embedOp, Matrix.of_apply]
    have hiff : (∀ k : Fin (n + a), k ∉ Set.range emb → y k = Fin.append x u k) ↔
        (fun i => y (Fin.castAdd a i)) = x := by
      constructor
      · intro h
        funext i
        rw [h (Fin.castAdd a i) ((hemb_range (Fin.castAdd a i)).mpr ⟨i, rfl⟩), Fin.append_left]
      · intro h k hk
        rcases (hemb_range k).mp hk with ⟨i, rfl⟩
        rw [Fin.append_left, ← h]
    by_cases h : (fun i => y (Fin.castAdd a i)) = x
    · rw [if_pos (hiff.mpr h), if_pos h]
      congr 1
      funext j
      simp [Fin.append_right, emb]
    · rw [if_neg (mt hiff.mp h), if_neg h]
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  rw [t2_kron_one_mul_conj_entry (embedOp U emb) (t2_tensorAncVec χ ρ) i₁ i₂ y₁ y₂]
  rw [← Fintype.sum_equiv (t2_appendEquiv n a) (fun p =>
    ∑ w : Qubits (n + a),
      embedOp U emb y₁ (Fin.append p.1 p.2) *
        t2_tensorAncVec χ ρ (i₁, Fin.append p.1 p.2) (i₂, w) *
        star (embedOp U emb y₂ w)) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have h1 : (∑ x : Qubits n, ∑ u : Qubits a, ∑ w : Qubits (n + a),
      embedOp U emb y₁ (Fin.append x u) *
        t2_tensorAncVec χ ρ (i₁, Fin.append x u) (i₂, w) *
        star (embedOp U emb y₂ w)) =
      ∑ u : Qubits a, ∑ w : Qubits (n + a),
        U (fun j => y₁ (Fin.natAdd n j)) u *
          t2_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u) (i₂, w) *
          star (embedOp U emb y₂ w) := by
    rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
    · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hemb_append y₁ (fun i => y₁ (Fin.castAdd a i)) u, if_pos rfl]
    · intro x _ hx
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun w _ => ?_
      rw [hemb_append y₁ x u, if_neg hx.symm, zero_mul, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have h2 : ∀ u : Qubits a,
      (∑ w : Qubits (n + a),
        U (fun j => y₁ (Fin.natAdd n j)) u *
          t2_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u) (i₂, w) *
          star (embedOp U emb y₂ w)) =
        ∑ v : Qubits a,
          U (fun j => y₁ (Fin.natAdd n j)) u *
            (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
              χ u * star (χ v)) *
            star (U (fun j => y₂ (Fin.natAdd n j)) v) := by
    intro u
    rw [← Fintype.sum_equiv (t2_appendEquiv n a) (fun p =>
      U (fun j => y₁ (Fin.natAdd n j)) u *
        t2_tensorAncVec χ ρ (i₁, Fin.append (fun i => y₁ (Fin.castAdd a i)) u)
          (i₂, Fin.append p.1 p.2) *
        star (embedOp U emb y₂ (Fin.append p.1 p.2))) _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun i => y₂ (Fin.castAdd a i))]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [hemb_append y₂ (fun i => y₂ (Fin.castAdd a i)) v, if_pos rfl]
      simp [t2_tensorAncVec, Fin.append_left, Fin.append_right]
    · intro x _ hx
      refine Finset.sum_eq_zero fun v _ => ?_
      rw [hemb_append y₂ x v, if_neg hx.symm, star_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [h2]
  simp only [t2_tensorAncVec, Matrix.of_apply, Matrix.mulVec, dotProduct]
  calc ∑ u : Qubits a, ∑ v : Qubits a,
        U (fun j => y₁ (Fin.natAdd n j)) u *
          (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
            χ u * star (χ v)) *
          star (U (fun j => y₂ (Fin.natAdd n j)) v)
      = ∑ u : Qubits a,
          (ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
            (U (fun j => y₁ (Fin.natAdd n j)) u * χ u)) *
          ∑ v : Qubits a, star (U (fun j => y₂ (Fin.natAdd n j)) v * χ v) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [star_mul]
          ring
    _ = ρ (i₁, fun i => y₁ (Fin.castAdd a i)) (i₂, fun i => y₂ (Fin.castAdd a i)) *
          (∑ u : Qubits a, U (fun j => y₁ (Fin.natAdd n j)) u * χ u) *
          star (∑ v : Qubits a, U (fun j => y₂ (Fin.natAdd n j)) v * χ v) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, star_sum]

private theorem t2_prependAnc_dataChannelRef {S : Set Gate} {n a : ℕ}
    (cAnc : Circuit S a) (B : AdaptiveCircuit S (n + a)) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    (t2_prependCircuit (t2_liftAncCircuit n cAnc) B).dataChannelRef m_ref ρ =
      t2_partialTraceAnc
        (B.channelRef m_ref (t2_tensorAncVec (cAnc.unitary.mulVec (t2_ket0Anc a)) ρ)) := by
  rw [t2_dataChannelRef_eq]
  refine congrArg t2_partialTraceAnc ?_
  dsimp only [t2_prependCircuit, AdaptiveCircuit.channelRef]
  rw [t2_foldr_gate_krausList, List.map_map]
  have hmap : (B.krausList.map ((fun K => ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
        t2_tensorAncVec (t2_ket0Anc a) ρ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) ∘
        fun K => K * (t2_liftAncCircuit n cAnc).unitary)) =
      (B.krausList.map fun K =>
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (t2_liftAncCircuit n cAnc).unitary) *
            t2_tensorAncVec (t2_ket0Anc a) ρ *
            ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (t2_liftAncCircuit n cAnc).unitary)ᴴ) *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) := by
    refine List.map_congr_left fun K _ => ?_
    simp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (K * (t2_liftAncCircuit n cAnc).unitary) =
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (t2_liftAncCircuit n cAnc).unitary) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmap, t2_liftAncCircuit_unitary, t2_kron_embedAnc_tensorAncVec]

private def t2_traceKraus {n a m_ref : ℕ} (j : Qubits a) :
    Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits (n + a)) ℂ :=
  (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
    Matrix.of fun (x : Qubits n) (y : Qubits (n + a)) =>
      if y = Fin.append x j then 1 else 0

private noncomputable def t2_traceKrausList (n a m_ref : ℕ) :
    List (Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits (n + a)) ℂ) :=
  (Finset.univ : Finset (Qubits a)).toList.map (t2_traceKraus (n := n) (m_ref := m_ref))

private theorem t2_partialTraceAnc_eq_kraus {n a m_ref : ℕ}
    (X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc X =
      ((t2_traceKrausList n a m_ref).map fun K => K * X * Kᴴ).sum := by
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  simp only [t2_partialTraceAnc, Matrix.of_apply, t2_traceKrausList, List.map_map]
  have hsum_list : ∀ (l : List (Qubits a)),
      ((l.map (fun j => t2_traceKraus (n := n) (m_ref := m_ref) j * X *
        (t2_traceKraus (n := n) (m_ref := m_ref) j)ᴴ)).sum) (i₁, x₁) (i₂, x₂) =
        (l.map fun j => X (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, Matrix.add_apply, ih]
        congr 1
        dsimp only [t2_traceKraus]
        rw [t2_kron_one_mul_conj_entry _ X i₁ i₂ x₁ x₂]
        rw [Finset.sum_eq_single (Fin.append x₁ j)]
        · simp only [Matrix.of_apply, ↓reduceIte, one_mul]
          rw [Finset.sum_eq_single (Fin.append x₂ j)]
          · simp
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz
          refine Finset.sum_eq_zero fun w _ => ?_
          simp [hz]
        · intro h; exact absurd (Finset.mem_univ _) h
  have hcomp : ((Finset.univ : Finset (Qubits a)).toList.map
        ((fun K => K * X * Kᴴ) ∘ t2_traceKraus (n := n) (m_ref := m_ref))) =
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        t2_traceKraus (n := n) (m_ref := m_ref) j * X *
          (t2_traceKraus (n := n) (m_ref := m_ref) j)ᴴ) := rfl
  rw [hcomp, hsum_list]
  symm
  exact Finset.sum_map_toList _ _

private theorem t2_traceKrausList_sum_conj_mul (n a m_ref : ℕ) :
    ((t2_traceKrausList n a m_ref).map fun K => Kᴴ * K).sum = 1 := by
  dsimp only [t2_traceKrausList]
  rw [List.map_map]
  have hterm : ∀ j : Qubits a,
      (t2_traceKraus (n := n) (m_ref := m_ref) j)ᴴ * t2_traceKraus (n := n) (m_ref := m_ref) j =
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
          Matrix.diagonal (fun y : Qubits (n + a) =>
            if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0) := by
    intro j
    dsimp only [t2_traceKraus]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul]
    congr 1
    ext y₁ y₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.diagonal_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      rw [if_pos rfl]
      by_cases hj : (fun k => y₁ (Fin.natAdd n k)) = j
      · rw [if_pos hj]
        rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
        · have hyeq : y₁ = Fin.append (fun i => y₁ (Fin.castAdd a i)) j := by
            rw [← hj]
            exact ((t2_appendEquiv n a).right_inv y₁).symm
          rw [if_pos hyeq, mul_one]
          simp
        · intro x _ hx
          have hne : y₁ ≠ Fin.append x j := by
            intro heq
            apply hx
            funext i
            rw [heq, Fin.append_left]
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hj]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : y₁ ≠ Fin.append x j := by
          intro heq
          apply hj
          funext k
          rw [heq, Fin.append_right]
        simp [hne]
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : y₁ = Fin.append x j
      · have h2 : y₂ ≠ Fin.append x j := fun h => hy (h1.trans h.symm)
        simp [h1, h2]
      · simp [h1]
  have hcomp : ((Finset.univ : Finset (Qubits a)).toList.map
        ((fun K => Kᴴ * K) ∘ t2_traceKraus (n := n) (m_ref := m_ref))) =
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
          Matrix.diagonal (fun y : Qubits (n + a) =>
            if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0)) := by
    refine List.map_congr_left fun j _ => ?_
    exact hterm j
  rw [hcomp]
  have hsum : ∀ (l : List (Qubits a)),
      (l.map fun j => (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun y : Qubits (n + a) =>
          if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0)).sum =
      (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
        Matrix.diagonal (fun y : Qubits (n + a) =>
          (l.map fun j => if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons j js ih =>
        simp only [List.map_cons, List.sum_cons, ih, ← Matrix.kronecker_add, ← Matrix.diagonal_add]
  rw [hsum]
  have hdiag : (fun y : Qubits (n + a) =>
      ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum) =
      fun _ => (1 : ℂ) := by
    funext y
    have hsum_eq : ((Finset.univ : Finset (Qubits a)).toList.map fun j =>
        if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0).sum =
        ∑ j : Qubits a, if (fun k => y (Fin.natAdd n k)) = j then (1 : ℂ) else 0 := by
      rw [← Finset.sum_map_toList]
    rw [hsum_eq, Finset.sum_ite_eq Finset.univ (fun k => y (Fin.natAdd n k))]
    simp
  rw [hdiag, Matrix.diagonal_one, Matrix.one_kronecker_one]

private theorem t2_partialTraceAnc_traceNorm_le {n a m_ref : ℕ}
    {X : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hX : X.IsHermitian) :
    WildeQIT.traceNorm (t2_partialTraceAnc X) ≤ WildeQIT.traceNorm X := by
  rw [t2_partialTraceAnc_eq_kraus]
  exact t2_cptp_traceNorm_le_rect (t2_traceKrausList n a m_ref)
    (t2_traceKrausList_sum_conj_mul n a m_ref) hX

private theorem t2_isDensityOperator_partialTraceAnc {n a m_ref : ℕ}
    {σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (t2_partialTraceAnc σ) := by
  rw [t2_partialTraceAnc_eq_kraus]
  refine ⟨t2_posSemidef_list_sum fun M hM => ?_, ?_⟩
  · rcases List.mem_map.mp hM with ⟨K, _, rfl⟩
    exact hσ.1.mul_mul_conjTranspose_same K
  · rw [t2_trace_list_map_kraus, t2_traceKrausList_sum_conj_mul, one_mul, hσ.2]

private def t2_liftAncMat {n a : ℕ} (χ : Qubits a → ℂ) :
    Matrix (Qubits (n + a)) (Qubits n) ℂ :=
  Matrix.of fun y x =>
    if (fun i => y (Fin.castAdd a i)) = x then χ (fun j => y (Fin.natAdd n j)) else 0

private theorem t2_tensorAncVec_eq_conj {n a m_ref : ℕ} (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    t2_tensorAncVec χ ρ =
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ t2_liftAncMat (n := n) χ) * ρ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ t2_liftAncMat (n := n) χ)ᴴ := by
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  rw [t2_kron_one_mul_conj_entry (t2_liftAncMat (n := n) χ) ρ i₁ i₂ y₁ y₂]
  rw [Finset.sum_eq_single (fun i => y₁ (Fin.castAdd a i))]
  · rw [Finset.sum_eq_single (fun i => y₂ (Fin.castAdd a i))]
    · simp only [t2_liftAncMat, Matrix.of_apply, ↓reduceIte, t2_tensorAncVec]
      ring
    · intro x₂ _ hx₂
      simp [t2_liftAncMat, hx₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x₁ _ hx₁
    refine Finset.sum_eq_zero fun x₂ _ => ?_
    simp [t2_liftAncMat, hx₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem t2_liftAncMat_conjTranspose_mul {n a : ℕ} (χ : Qubits a → ℂ) :
    (t2_liftAncMat (n := n) χ)ᴴ * t2_liftAncMat (n := n) χ =
      ((∑ z : Qubits a, ‖χ z‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, t2_liftAncMat, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Fintype.sum_equiv (t2_appendEquiv n a) (fun p =>
    star (if p.1 = x₁ then χ p.2 else 0) * (if p.1 = x₂ then χ p.2 else 0)) _ (fun p => by
      simp [t2_appendEquiv, Fin.append_left, Fin.append_right])]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₁]
  · by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, mul_one]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    · simp [hx]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem t2_kron_liftAncMat_conjTranspose_mul {n a m_ref : ℕ} (χ : Qubits a → ℂ) :
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ t2_liftAncMat (n := n) χ)ᴴ *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ t2_liftAncMat (n := n) χ) =
      ((∑ z : Qubits a, ‖χ z‖ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    one_mul, t2_liftAncMat_conjTranspose_mul]
  ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
  by_cases hi : i₁ = i₂ <;> by_cases hx : x₁ = x₂ <;> simp [hi, hx]

private theorem t2_isDensityOperator_tensorAncVec {n a m_ref : ℕ}
    {χ : Qubits a → ℂ} (hχ : (∑ z : Qubits a, ‖χ z‖ ^ 2) = 1)
    {ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (t2_tensorAncVec χ ρ) := by
  rw [t2_tensorAncVec_eq_conj]
  refine ⟨hρ.1.mul_mul_conjTranspose_same _, ?_⟩
  rw [Matrix.trace_mul_cycle, t2_kron_liftAncMat_conjTranspose_mul, hχ,
    Complex.ofReal_one, one_smul, one_mul, hρ.2]

private theorem t2_tensorAncVec_phase {n a m_ref : ℕ} (Φ : ℝ) (χ : Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    t2_tensorAncVec (fun z => Complex.exp ((Φ : ℂ) * Complex.I) * χ z) ρ =
      t2_tensorAncVec χ ρ := by
  ext p₁ p₂
  simp only [t2_tensorAncVec, Matrix.of_apply]
  have hunit : Complex.exp ((Φ : ℂ) * Complex.I) *
      star (Complex.exp ((Φ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
    simp
  rw [star_mul]
  calc ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
        (Complex.exp ((Φ : ℂ) * Complex.I) * χ (fun j => p₁.2 (Fin.natAdd n j))) *
        (star (χ (fun j => p₂.2 (Fin.natAdd n j))) * star (Complex.exp ((Φ : ℂ) * Complex.I)))
      = ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
          χ (fun j => p₁.2 (Fin.natAdd n j)) * star (χ (fun j => p₂.2 (Fin.natAdd n j))) *
          (Complex.exp ((Φ : ℂ) * Complex.I) * star (Complex.exp ((Φ : ℂ) * Complex.I))) := by ring
    _ = _ := by rw [hunit, mul_one]

private theorem t2_channelWithAnc_approx_le {S : Set Gate}
    (hS : ∀ g ∈ S, g.IsUnitary) {n a : ℕ}
    (B : AdaptiveCircuit S (n + a))
    {χ₁ χ₂ : Qubits a → ℂ}
    (hχ₁ : (∑ z : Qubits a, ‖χ₁ z‖ ^ 2) = 1)
    (hχ₂ : (∑ z : Qubits a, ‖χ₂ z‖ ^ 2) = 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (Φ : ℝ)
    (hdist : Real.sqrt (∑ z : Qubits a,
      ‖Complex.exp ((Φ : ℂ) * Complex.I) * χ₁ z - χ₂ z‖ ^ 2) ≤ δ)
    (m_ref : ℕ)
    {ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceDist
      (t2_partialTraceAnc (B.channelRef m_ref (t2_tensorAncVec χ₁ ρ)))
      (t2_partialTraceAnc (B.channelRef m_ref (t2_tensorAncVec χ₂ ρ))) ≤ 2 * δ := by
  let χ₁' : Qubits a → ℂ := fun z => Complex.exp ((Φ : ℂ) * Complex.I) * χ₁ z
  have hχ₁' : (∑ z : Qubits a, ‖χ₁' z‖ ^ 2) = 1 := by
    calc ∑ z : Qubits a, ‖χ₁' z‖ ^ 2
        = ∑ z : Qubits a, ‖χ₁ z‖ ^ 2 := by
            refine Finset.sum_congr rfl fun z _ => ?_
            simp [χ₁', Complex.norm_exp_ofReal_mul_I]
      _ = 1 := hχ₁
  have hten₁ : t2_tensorAncVec χ₁' ρ = t2_tensorAncVec χ₁ ρ :=
    t2_tensorAncVec_phase Φ χ₁ ρ
  rw [← hten₁]
  let M₁ := (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ t2_liftAncMat (n := n) χ₁'
  let M₂ := (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ t2_liftAncMat (n := n) χ₂
  let Δ := t2_tensorAncVec χ₁' ρ - t2_tensorAncVec χ₂ ρ
  have hΔ_eq : Δ = M₁ * ρ * M₁ᴴ - M₂ * ρ * M₂ᴴ := by
    dsimp [Δ, M₁, M₂]
    rw [t2_tensorAncVec_eq_conj (n := n) χ₁' ρ, t2_tensorAncVec_eq_conj (n := n) χ₂ ρ]
  have hΔ_herm : Δ.IsHermitian :=
    (hρ.1.mul_mul_conjTranspose_same M₁).isHermitian.sub
      (hρ.1.mul_mul_conjTranspose_same M₂).isHermitian |> fun h => by
        rw [← hΔ_eq] at h; exact h
  have hΔ_bound : WildeQIT.traceNorm Δ ≤ 2 * δ := by
    obtain ⟨S_u, hS_u, hnorm⟩ := t2_traceNorm_eq_trace_unitary hΔ_herm
    rw [hnorm]
    let R := CFC.sqrt ρ
    have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg ρ
    have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef hR_nonneg).isHermitian
    have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
    have hRRH : R * Rᴴ = ρ := by rw [hR_herm.eq, hRR]
    let A := (M₁ - M₂) * R
    let B₁ := M₁ * R
    let B₂ := M₂ * R
    have hΔ_fac : Δ = A * B₁ᴴ + B₂ * Aᴴ := by
      rw [hΔ_eq]
      dsimp [A, B₁, B₂]
      conv_lhs => rw [← hRRH]
      simp only [Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.conjTranspose_sub, Matrix.mul_assoc]
      abel
    have hM₁_iso : M₁ᴴ * M₁ = 1 := by
      dsimp [M₁]
      rw [t2_kron_liftAncMat_conjTranspose_mul, hχ₁', Complex.ofReal_one, one_smul]
    have hM₂_iso : M₂ᴴ * M₂ = 1 := by
      dsimp [M₂]
      rw [t2_kron_liftAncMat_conjTranspose_mul, hχ₂, Complex.ofReal_one, one_smul]
    have hF_R : (Matrix.trace (R * Rᴴ)).re = 1 := by
      rw [hRRH, hρ.2, Complex.one_re]
    have hF_B₁ : (Matrix.trace (B₁ * B₁ᴴ)).re = 1 := by
      have h1 : Matrix.trace (B₁ * B₁ᴴ) = Matrix.trace (B₁ᴴ * B₁) := Matrix.trace_mul_comm _ _
      have h2 : B₁ᴴ * B₁ = Rᴴ * R := by
        dsimp [B₁]
        calc (M₁ * R)ᴴ * (M₁ * R) = Rᴴ * (M₁ᴴ * M₁) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * R := by rw [hM₁_iso, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_mul_comm, hF_R]
    have hF_B₂ : (Matrix.trace (B₂ * B₂ᴴ)).re = 1 := by
      have h1 : Matrix.trace (B₂ * B₂ᴴ) = Matrix.trace (B₂ᴴ * B₂) := Matrix.trace_mul_comm _ _
      have h2 : B₂ᴴ * B₂ = Rᴴ * R := by
        dsimp [B₂]
        calc (M₂ * R)ᴴ * (M₂ * R) = Rᴴ * (M₂ᴴ * M₂) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * R := by rw [hM₂_iso, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_mul_comm, hF_R]
    have hMdiff : M₁ - M₂ =
        (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ t2_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z) := by
      ext ⟨i₁, y₁⟩ ⟨i₂, x₂⟩
      by_cases h : i₁ = i₂
      · subst h
        simp only [M₁, M₂, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply, ↓reduceIte,
          one_mul, t2_liftAncMat, Matrix.of_apply]
        split_ifs <;> simp
      · simp [M₁, M₂, h]
    have hF_A : (Matrix.trace (A * Aᴴ)).re ≤ δ ^ 2 := by
      have h1 : Matrix.trace (A * Aᴴ) = Matrix.trace (Aᴴ * A) := Matrix.trace_mul_comm _ _
      have h2 : Aᴴ * A = ((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • (Rᴴ * R) := by
        dsimp [A]
        rw [hMdiff]
        calc (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                t2_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z)) * R)ᴴ *
              (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                t2_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z)) * R)
            = Rᴴ * (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                t2_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z))ᴴ *
              ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ
                t2_liftAncMat (n := n) (fun z => χ₁' z - χ₂ z))) * R := by
                simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = Rᴴ * (((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • 1) * R := by
                rw [t2_kron_liftAncMat_conjTranspose_mul]
          _ = ((∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2 : ℝ) : ℂ) • (Rᴴ * R) := by
                simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      rw [h1, h2, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm, hRRH, hρ.2, mul_one,
        Complex.ofReal_re]
      have hsq : Real.sqrt (∑ z : Qubits a, ‖χ₁' z - χ₂ z‖ ^ 2) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hdist 2
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun z _ => sq_nonneg _)] at hsq
    have hsqrt_A : Real.sqrt (Matrix.trace (A * Aᴴ)).re ≤ δ := by
      calc Real.sqrt (Matrix.trace (A * Aᴴ)).re
          ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hF_A
        _ = δ := Real.sqrt_sq hδ
    have hterm1 : ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ ≤ δ := by
      calc ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖
          ≤ Real.sqrt (Matrix.trace ((S_u * A) * (S_u * A)ᴴ)).re *
              Real.sqrt (Matrix.trace (B₁ * B₁ᴴ)).re :=
              t2_frobenius_cauchy_schwarz (S_u * A) B₁
        _ = Real.sqrt (Matrix.trace (A * Aᴴ)).re * 1 := by
              rw [t2_trace_unitary_mul_frobenius hS_u, hF_B₁, Real.sqrt_one]
        _ ≤ δ := by rwa [mul_one]
    have hterm2 : ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ ≤ δ := by
      calc ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖
          ≤ Real.sqrt (Matrix.trace ((S_u * B₂) * (S_u * B₂)ᴴ)).re *
              Real.sqrt (Matrix.trace (A * Aᴴ)).re :=
              t2_frobenius_cauchy_schwarz (S_u * B₂) A
        _ = 1 * Real.sqrt (Matrix.trace (A * Aᴴ)).re := by
              rw [t2_trace_unitary_mul_frobenius hS_u, hF_B₂, Real.sqrt_one]
        _ ≤ δ := by rwa [one_mul]
    have htr_SΔ : Matrix.trace (S_u * Δ) =
        Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ) := by
      rw [hΔ_fac, Matrix.mul_add, Matrix.trace_add,
        ← Matrix.mul_assoc S_u A B₁ᴴ, ← Matrix.mul_assoc S_u B₂ Aᴴ]
    calc (Matrix.trace (S_u * Δ)).re
        ≤ ‖Matrix.trace (S_u * Δ)‖ := Complex.re_le_norm _
      _ = ‖Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ)‖ := by rw [htr_SΔ]
      _ ≤ ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ + ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ := norm_add_le _ _
      _ ≤ δ + δ := add_le_add hterm1 hterm2
      _ = 2 * δ := by ring
  unfold WildeQIT.traceDist
  rw [← t2_partialTraceAnc_sub, t2_channelRef_sub]
  have hcptp : WildeQIT.traceNorm (B.channelRef m_ref Δ) ≤ WildeQIT.traceNorm Δ := by
    dsimp only [AdaptiveCircuit.channelRef]
    have hmap : (B.krausList.map fun K =>
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K) * Δ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ) =
        ((B.krausList.map fun K => (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K).map
          fun K => K * Δ * Kᴴ) := by
      rw [List.map_map]; rfl
    rw [hmap]
    exact t2_cptp_traceNorm_le
      (B.krausList.map fun K => (1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)
      (t2_channelRef_kraus_sum_one hS B m_ref) hΔ_herm
  exact (t2_partialTraceAnc_traceNorm_le (t2_channelRef_isHermitian B hΔ_herm)).trans
    (hcptp.trans hΔ_bound)

/-! ### Step 2: Norm-Square, Wire Manipulation, State Injection, Phase Halving -/

private theorem t2_norm_sq_basisVec (b : Bool) :
    ‖basisVec b false‖ ^ 2 + ‖basisVec b true‖ ^ 2 = 1 := by
  cases b <;> simp [basisVec]

private theorem t2_norm_sq_plusVec :
    ‖plusVec false‖ ^ 2 + ‖plusVec true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  simp only [plusVec, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

private theorem t2_resourceVec_false (θ : ℝ) :
    resourceVec θ false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

private theorem t2_resourceVec_true (θ : ℝ) :
    resourceVec θ true = Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

private theorem t2_norm_sq_resourceVec (θ : ℝ) :
    ‖resourceVec θ false‖ ^ 2 + ‖resourceVec θ true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [t2_resourceVec_false, t2_resourceVec_true]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

private theorem t2_sum_bool_mul_star {v : Bool → ℂ} (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1) :
    (∑ b : Bool, v b * star (v b)) = 1 := by
  rw [Fintype.sum_bool]
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    change z * starRingEnd ℂ z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul (v false), hmul (v true), ← Complex.ofReal_add, add_comm, hv, Complex.ofReal_one]

private theorem t2_setWire_self {N : ℕ} (q : Fin N) (b : Bool) (x : Qubits N) :
    t2_setWire q b x q = b := by
  dsimp only [t2_setWire]
  exact Function.update_self q b x

private theorem t2_setWire_of_ne {N : ℕ} {q a : Fin N} (h : a ≠ q) (b : Bool) (x : Qubits N) :
    t2_setWire q b x a = x a := by
  dsimp only [t2_setWire]
  exact Function.update_of_ne h b x

private theorem t2_setWire_idem {N : ℕ} (q : Fin N) (b b' : Bool) (x : Qubits N) :
    t2_setWire q b (t2_setWire q b' x) = t2_setWire q b x := by
  funext a
  by_cases ha : a = q <;> simp [t2_setWire, ha]

private theorem t2_setWire_comm {N : ℕ} {q q' : Fin N} (h : q ≠ q') (b b' : Bool) (x : Qubits N) :
    t2_setWire q b (t2_setWire q' b' x) = t2_setWire q' b' (t2_setWire q b x) := by
  funext a
  by_cases haq : a = q
  · subst haq; simp [t2_setWire, h]
  · by_cases haq' : a = q'
    · subst haq'; simp [t2_setWire, h.symm]
    · simp [t2_setWire, haq, haq']

private def t2_swapBit {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) : Qubits N :=
  t2_setWire q (if x q = c then d else if x q = d then c else x q) x

private theorem t2_swapBit_invol {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    t2_swapBit q c d (t2_swapBit q c d x) = x := by
  funext a
  by_cases ha : a = q
  · subst ha
    cases hx : x a <;> cases c <;> cases d <;> simp [t2_swapBit, t2_setWire_self, hx]
  · simp [t2_swapBit, t2_setWire_of_ne ha]

private theorem t2_swapBit_apply_eq_iff {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    t2_swapBit q c d x q = d ↔ x q = c := by
  simp only [t2_swapBit, t2_setWire_self]
  cases hxc : x q <;> cases hc : c <;> cases hd : d <;> simp

private theorem t2_hasPureWire_traceAndSet_self {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_HasPureWire q v (t2_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire_self, t2_setWire_idem]
  have hsum : (∑ b : Bool, (∑ b' : Bool, σ (p₁.1, t2_setWire q b' p₁.2) (p₂.1, t2_setWire q b' p₂.2)) *
      v b * star (v b)) =
      (∑ b' : Bool, σ (p₁.1, t2_setWire q b' p₁.2) (p₂.1, t2_setWire q b' p₂.2)) *
        (∑ b : Bool, v b * star (v b)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum, t2_sum_bool_mul_star hv, mul_one]

private theorem t2_hasPureWire_traceAndSet_other {N m_ref : ℕ} {q q' : Fin N} (hq : q ≠ q')
    (v u : Bool → ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : t2_HasPureWire q' u σ) :
    t2_HasPureWire q' u (t2_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire_of_ne hq]
  have h1 : ∀ b b' : Bool,
      σ (p₁.1, t2_setWire q b (t2_setWire q' b' p₁.2))
        (p₂.1, t2_setWire q b (t2_setWire q' b' p₂.2)) =
      σ (p₁.1, t2_setWire q' b' (t2_setWire q b p₁.2))
        (p₂.1, t2_setWire q' b' (t2_setWire q b p₂.2)) := by
    intro b b'
    rw [t2_setWire_comm hq, t2_setWire_comm hq]
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : ∀ b : Bool,
      (∑ b' : Bool, σ (p₁.1, t2_setWire q' b' (t2_setWire q b p₁.2))
        (p₂.1, t2_setWire q' b' (t2_setWire q b p₂.2))) *
          u (p₁.2 q') * star (u (p₂.2 q')) =
      σ (p₁.1, t2_setWire q b p₁.2) (p₂.1, t2_setWire q b p₂.2) := by
    intro b
    have := congrFun (congrFun hσ (p₁.1, t2_setWire q b p₁.2)) (p₂.1, t2_setWire q b p₂.2)
    simpa [t2_traceAndSetWire, t2_setWire_of_ne hq.symm] using this
  have hsum : (∑ x : Bool, (∑ y : Bool, σ (p₁.1, t2_setWire q' x (t2_setWire q y p₁.2))
        (p₂.1, t2_setWire q' x (t2_setWire q y p₂.2)))) *
      v (p₁.2 q) * star (v (p₂.2 q)) * u (p₁.2 q') * star (u (p₂.2 q')) =
      (∑ y : Bool, (∑ x : Bool, σ (p₁.1, t2_setWire q' x (t2_setWire q y p₁.2))
        (p₂.1, t2_setWire q' x (t2_setWire q y p₂.2))) * u (p₁.2 q') * star (u (p₂.2 q'))) *
      v (p₁.2 q) * star (v (p₂.2 q)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => by ring))
  rw [hsum]
  simp_rw [h2]

private theorem t2_hasPureWire_tensorAncVec_of_factor {n a m_ref : ℕ}
    (k : Fin a) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (χ : Qubits a → ℂ) (rest : Qubits a → ℂ)
    (hχ : ∀ z, χ z = v (z k) * rest z)
    (hrest : ∀ b z, rest (t2_setWire k b z) = rest z)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    t2_HasPureWire (Fin.natAdd n k) v (t2_tensorAncVec χ ρ) := by
  ext p₁ p₂
  simp only [t2_traceAndSetWire, t2_tensorAncVec, Matrix.of_apply]
  have hcast : ∀ b (x : Qubits (n + a)) (i : Fin n),
      t2_setWire (Fin.natAdd n k) b x (Fin.castAdd a i) = x (Fin.castAdd a i) := by
    intro b x i
    apply t2_setWire_of_ne
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hnat : ∀ b (x : Qubits (n + a)),
      (fun j : Fin a => t2_setWire (Fin.natAdd n k) b x (Fin.natAdd n j)) =
        t2_setWire k b (fun j : Fin a => x (Fin.natAdd n j)) := by
    intro b x
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [t2_setWire_self]
    · have hne : Fin.natAdd n j ≠ Fin.natAdd n k := fun h => hjk (Fin.natAdd_injective a n h)
      simp [t2_setWire_of_ne hne, t2_setWire_of_ne hjk]
  have hterm : ∀ b : Bool,
      ρ (p₁.1, fun i => t2_setWire (Fin.natAdd n k) b p₁.2 (Fin.castAdd a i))
          (p₂.1, fun i => t2_setWire (Fin.natAdd n k) b p₂.2 (Fin.castAdd a i)) *
        χ (fun j => t2_setWire (Fin.natAdd n k) b p₁.2 (Fin.natAdd n j)) *
        star (χ (fun j => t2_setWire (Fin.natAdd n k) b p₂.2 (Fin.natAdd n j))) =
      (ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
        rest (fun j => p₁.2 (Fin.natAdd n j)) *
        star (rest (fun j => p₂.2 (Fin.natAdd n j)))) *
        (v b * star (v b)) := by
    intro b
    simp_rw [hcast, hnat, hχ, t2_setWire_self, hrest, star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum, t2_sum_bool_mul_star hv, mul_one]
  rw [hχ (fun j => p₁.2 (Fin.natAdd n j)), hχ (fun j => p₂.2 (Fin.natAdd n j))]
  simp only [star_mul']
  ring

private theorem t2_unitConj_apply {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (r₁ r₂ : Fin m_ref) (y₁ y₂ : Qubits N) :
    t2_unitConj U σ (r₁, y₁) (r₂, y₂) =
      ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        U y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (U y₂ x₂) := by
  simp only [t2_unitConj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_comm]
  have h1 : (∑ x₂ : Qubits N, ∑ r'' : Fin m_ref,
      (∑ r' : Fin m_ref, ∑ x₁ : Qubits N,
        (if r₁ = r' then 1 else 0) * U y₁ x₁ * σ (r', x₁) (r'', x₂)) *
        (star (if r₂ = r'' then (1 : ℂ) else 0) * star (U y₂ x₂))) =
      ∑ x₂ : Qubits N,
        (∑ x₁ : Qubits N, U y₁ x₁ * σ (r₁, x₁) (r₂, x₂)) * star (U y₂ x₂) := by
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [Fintype.sum_eq_single r₂ (fun r'' hr'' => by simp [hr''.symm])]
    simp only [↓reduceIte, star_one, one_mul]
    congr 1
    rw [Fintype.sum_eq_single r₁ (fun r' hr' => by simp [hr'.symm])]
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  rw [Finset.sum_mul]

private theorem t2_unitConj_mul {N m_ref : ℕ}
    (A B : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_unitConj A (t2_unitConj B σ) = t2_unitConj (A * B) σ := by
  simp only [t2_unitConj]
  have hk : ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (A * B)) =
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ A) *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hk, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem t2_unitConj_one {N m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_unitConj (1 : Matrix (Qubits N) (Qubits N) ℂ) σ = σ := by
  simp [t2_unitConj]

private theorem t2_embedOp_swapBit_eq {k N : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (b : Bool) (y x : Qubits N) :
    embedOp M w y x = embedOp M w (t2_setWire q b y) (t2_swapBit q (y q) b x) := by
  have hcomp_y : (t2_setWire q b y) ∘ w = y ∘ w := by
    funext i
    dsimp only [Function.comp_apply]
    exact t2_setWire_of_ne (fun h => hq ⟨i, h⟩) b y
  by_cases hxy : x q = y q
  · have hswap : t2_swapBit q (y q) b x = t2_setWire q b x := by
      simp [t2_swapBit, hxy]
    have hcomp_x : (t2_setWire q b x) ∘ w = x ∘ w := by
      funext i
      dsimp only [Function.comp_apply]
      exact t2_setWire_of_ne (fun h => hq ⟨i, h⟩) b x
    rw [hswap]
    simp only [embedOp, Matrix.of_apply, hcomp_y, hcomp_x]
    congr 1
    apply propext
    constructor
    · intro h a ha
      by_cases haq : a = q
      · subst haq; simp [t2_setWire_self]
      · simp [t2_setWire_of_ne haq, h a ha]
    · intro h a ha
      by_cases haq : a = q
      · subst haq; exact hxy.symm
      · have := h a ha
        simpa [t2_setWire_of_ne haq] using this
  · have h1 : embedOp M w y x = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg (fun h => hxy (h q hq).symm)]
    have h2 : embedOp M w (t2_setWire q b y) (t2_swapBit q (y q) b x) = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg]
      intro h
      have hq' := h q hq
      rw [t2_setWire_self] at hq'
      have hx' : t2_swapBit q (y q) b x q = b := hq'.symm
      rw [t2_swapBit_apply_eq_iff] at hx'
      exact hxy hx'
    rw [h1, h2]

private theorem t2_traceAndSetWire_unitConj_embedOp {k N m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_unitConj (embedOp M w) (t2_traceAndSetWire q v σ) =
      t2_traceAndSetWire q v (t2_unitConj (embedOp M w) σ) := by
  ext p₁ p₂
  rcases p₁ with ⟨r₁, y₁⟩
  rcases p₂ with ⟨r₂, y₂⟩
  rw [t2_unitConj_apply]
  simp only [t2_traceAndSetWire, Matrix.of_apply, t2_unitConj_apply]
  have hleft : (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
      embedOp M w y₁ x₁ *
        ((∑ b : Bool, σ (r₁, t2_setWire q b x₁) (r₂, t2_setWire q b x₂)) *
          v (x₁ q) * star (v (x₂ q))) *
        star (embedOp M w y₂ x₂)) =
      (∑ b : Bool, ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        embedOp M w y₁ x₁ * σ (r₁, t2_setWire q b x₁) (r₂, t2_setWire q b x₂) *
          star (embedOp M w y₂ x₂)) *
        v (y₁ q) * star (v (y₂ q)) := by
    have hterm : ∀ x₁ x₂ : Qubits N,
        embedOp M w y₁ x₁ *
          ((∑ b : Bool, σ (r₁, t2_setWire q b x₁) (r₂, t2_setWire q b x₂)) *
            v (x₁ q) * star (v (x₂ q))) *
          star (embedOp M w y₂ x₂) =
        ∑ b : Bool,
          (embedOp M w y₁ x₁ * σ (r₁, t2_setWire q b x₁) (r₂, t2_setWire q b x₂) *
            star (embedOp M w y₂ x₂)) *
            v (y₁ q) * star (v (y₂ q)) := by
      intro x₁ x₂
      by_cases hx₁ : x₁ q = y₁ q
      · by_cases hx₂ : x₂ q = y₂ q
        · rw [hx₁, hx₂]
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        · have h0 : embedOp M w y₂ x₂ = 0 := by
            simp only [embedOp, Matrix.of_apply]
            exact if_neg (fun h => hx₂ (h q hq).symm)
          simp [h0]
      · have h0 : embedOp M w y₁ x₁ = 0 := by
          simp only [embedOp, Matrix.of_apply]
          exact if_neg (fun h => hx₁ (h q hq).symm)
        simp [h0]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl (fun x₁ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
  rw [hleft]
  congr 2
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have reindex : ∀ (f : Qubits N → Qubits N → ℂ),
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f x₁ x₂) =
        ∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f (t2_swapBit q (y₁ q) b x₁) (t2_swapBit q (y₂ q) b x₂) := by
    intro f
    refine Fintype.sum_equiv
      ⟨t2_swapBit q (y₁ q) b, t2_swapBit q (y₁ q) b, t2_swapBit_invol q (y₁ q) b, t2_swapBit_invol q (y₁ q) b⟩
      _ _ (fun x₁ => ?_)
    refine Fintype.sum_equiv
      ⟨t2_swapBit q (y₂ q) b, t2_swapBit q (y₂ q) b, t2_swapBit_invol q (y₂ q) b, t2_swapBit_invol q (y₂ q) b⟩
      _ _ (fun x₂ => ?_)
    dsimp only [Equiv.coe_fn_mk]
    rw [t2_swapBit_invol, t2_swapBit_invol]
  rw [reindex (fun x₁ x₂ =>
    embedOp M w (t2_setWire q b y₁) x₁ * σ (r₁, x₁) (r₂, x₂) *
      star (embedOp M w (t2_setWire q b y₂) x₂))]
  refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
  rw [← t2_embedOp_swapBit_eq M w hq b y₁ x₁, ← t2_embedOp_swapBit_eq M w hq b y₂ x₂]
  by_cases hx₁ : x₁ q = y₁ q
  · by_cases hx₂ : x₂ q = y₂ q
    · have hs₁ : t2_setWire q b x₁ = t2_swapBit q (y₁ q) b x₁ := by simp [t2_swapBit, hx₁]
      have hs₂ : t2_setWire q b x₂ = t2_swapBit q (y₂ q) b x₂ := by simp [t2_swapBit, hx₂]
      rw [hs₁, hs₂]
    · have h0 : embedOp M w y₂ x₂ = 0 := by
        simp only [embedOp, Matrix.of_apply]
        exact if_neg (fun h => hx₂ (h q hq).symm)
      simp [h0]
  · have h0 : embedOp M w y₁ x₁ = 0 := by
      simp only [embedOp, Matrix.of_apply]
      exact if_neg (fun h => hx₁ (h q hq).symm)
    simp [h0]

private theorem t2_proj_eq_embedOp {N : ℕ} (q : Fin N) (b : Bool) :
    AdaptiveCircuit.proj q b =
      embedOp (Matrix.diagonal fun a : Qubits 1 => if a 0 = b then 1 else 0)
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) := by
  ext y z
  simp only [AdaptiveCircuit.proj, embedOp, Matrix.diagonal_apply, Matrix.of_apply]
  have hw0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  by_cases hyz : y = z
  · subst hyz; simp [hw0]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin N, a ∉ Set.range
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
          z ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)
      · exfalso; apply hyz; funext a
        by_cases ha : a = q
        · subst ha; simpa [hw0] using congrFun h2 0
        · exact h1 a (by rintro ⟨i, hi⟩; exact ha hi.symm)
      · rw [if_neg h2]
    · rw [if_neg h1]

private theorem t2_traceAndSetWire_unitConj_proj {N m_ref : ℕ} {q' q : Fin N} (hq : q ≠ q')
    (b : Bool) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_unitConj (AdaptiveCircuit.proj q' b) (t2_traceAndSetWire q v σ) =
      t2_traceAndSetWire q v (t2_unitConj (AdaptiveCircuit.proj q' b) σ) := by
  rw [t2_proj_eq_embedOp]
  apply t2_traceAndSetWire_unitConj_embedOp
  rintro ⟨i, hi⟩
  exact hq hi.symm

private theorem t2_submatrix1_one :
    ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : y 0 = z 0
  · have hyz : y = z := by funext i; fin_cases i; exact h
    simp [hyz]
  · have hyz : y ≠ z := fun heq => h (congrFun heq 0)
    simp [h, hyz]

private theorem t2_submatrix1_mul (A B : Matrix Bool Bool ℂ) :
    ((A * B).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) =
      (A.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
        (B.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simp [Equiv.funUnique]

private theorem t2_rot_zero : rot 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp [rot]

private theorem t2_rot_add (α β : ℝ) : rot (α + β) = rot α * rot β := by
  ext a b
  cases a <;> cases b <;> simp [rot, Matrix.mul_apply]
  rw [add_mul, Complex.exp_add]

private theorem t2_rotOnWire_zero {N : ℕ} (q : Fin N) : t2_rotOnWire 0 q = 1 := by
  unfold t2_rotOnWire
  rw [t2_rot_zero]
  change embedOp ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0)
    (fun b : Qubits 1 => b 0)) _ = 1
  rw [t2_submatrix1_one, embedOp_one]

private theorem t2_rotOnWire_add {N : ℕ} (α β : ℝ) (q : Fin N) :
    t2_rotOnWire (α + β) q = t2_rotOnWire α q * t2_rotOnWire β q := by
  unfold t2_rotOnWire
  rw [t2_rot_add]
  change embedOp (((rot α * rot β).submatrix (fun b : Qubits 1 => b 0)
      (fun b : Qubits 1 => b 0))) _ =
    embedOp ((rot α).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _ *
      embedOp ((rot β).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _
  rw [t2_submatrix1_mul, t2_embedOp_mul]

private lemma t2_rot_pi_div_4 : rot (Real.pi / 2 ^ 2) = gateT := by
  ext a b
  cases a <;> cases b <;> simp [rot, gateT]
  congr 1; ring

private lemma t2_rot_pi_div_2 : rot (Real.pi / 2 ^ 1) = gateT * gateT := by
  ext a b
  cases a <;> cases b <;> simp [rot, gateT, Matrix.mul_apply]
  rw [← Complex.exp_add,
    show Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 = ↑(Real.pi / 2) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private theorem t2_embedOp_submatrix1 {n : ℕ} (M : Matrix Bool Bool ℂ)
    (w : Fin 1 ↪ Fin n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) w =
      Matrix.of fun y z : Qubits n =>
        if ∀ a : Fin n, a ≠ w 0 → y a = z a then M (y (w 0)) (z (w 0)) else 0 := by
  ext y z
  have hr : ∀ a : Fin n, (a ∉ Set.range w) ↔ a ≠ w 0 := by
    intro a
    constructor
    · intro h heq; exact h ⟨0, heq.symm⟩
    · rintro h ⟨i, hi⟩; fin_cases i; exact h hi.symm
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply]
  rw [if_congr (forall_congr' fun a => imp_congr_left (hr a)) rfl rfl]

private theorem t2_rotOnWire_apply {N : ℕ} (θ : ℝ) (q : Fin N) (y x : Qubits N) :
    t2_rotOnWire θ q y x = if y = x then rot θ (y q) (y q) else 0 := by
  change embedOp ((rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) y x = _
  rw [t2_embedOp_submatrix1, Matrix.of_apply]
  have hq0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  rw [hq0]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx]
    split_ifs with h1
    · have hq : y q ≠ x q := fun hq => by
        apply hyx; funext a
        by_cases ha : a = q
        · subst ha; exact hq
        · exact h1 a ha
      simp [rot, Matrix.diagonal_apply]
      intro h; exact absurd h hq
    · rfl

private noncomputable def t2_resetFalseCirc : Circuit CliffordT 1 :=
  [app1 hadamard t2_hadamard_mem 0]

private noncomputable def t2_resetTrueCirc : Circuit CliffordT 1 :=
  [app1 hadamard t2_hadamard_mem 0] ++ List.replicate 4 (app1 gateT t2_gateT_mem 0)

private theorem t2_resetFalseCirc_size : t2_resetFalseCirc.size ≤ 1 := by
  simp [t2_resetFalseCirc, Circuit.size]

private theorem t2_resetTrueCirc_size : t2_resetTrueCirc.size ≤ 5 := by
  simp [t2_resetTrueCirc, Circuit.size]

private theorem t2_gateT_pow_4 : gateT ^ 4 = pauliZ := by
  ext a b
  have hpow : (gateT ^ 4) a b = if a = b then (gateT a a) ^ 4 else 0 := by
    have h : gateT ^ 4 = Matrix.diagonal (fun x => (if x then Complex.exp (Complex.I * Real.pi / 4) else 1) ^ 4) := by
      dsimp [gateT]
      rw [Matrix.diagonal_pow]
      rfl
    rw [h, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [gateT]
    · simp [hab]
  rw [hpow]
  cases a <;> cases b <;> simp [gateT, pauliZ]
  rw [← Complex.exp_nat_mul]
  have hpi : ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_pi_mul_I]

private theorem t2_gateApp1_unitary_eq (M : Matrix Bool Bool ℂ) (hm : Gate.ofMatrix1 M ∈ CliffordT) :
    embedOp (app1 M hm (0 : Fin 1)).gate.mat (app1 M hm (0 : Fin 1)).wires =
      M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
  change embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) = _
  ext y z
  have hrange : ∀ a : Fin 1, a ∈ Set.range
      (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) :=
    fun a => ⟨0, Fin.ext (by simp)⟩
  dsimp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply]
  rw [if_pos (fun a ha => absurd (hrange a) ha)]
  rfl

private theorem t2_resetFalseCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp t2_resetFalseCirc.unitary (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then hadamard (y q) (z q) else 0 := by
  have hu : t2_resetFalseCirc.unitary =
      hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [t2_resetFalseCirc, t2_unitary_cons, t2_unitary_nil, one_mul]
    exact t2_gateApp1_unitary_eq hadamard t2_hadamard_mem
  rw [hu, t2_embedOp_submatrix1]
  rfl

private theorem t2_resetTrueCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp t2_resetTrueCirc.unitary (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then (pauliZ * hadamard) (y q) (z q) else 0 := by
  have hu : t2_resetTrueCirc.unitary =
      (pauliZ * hadamard).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [t2_resetTrueCirc, t2_unitary_append, t2_unitary_replicate, t2_unitary_cons, t2_unitary_nil, one_mul]
    rw [t2_gateApp1_unitary_eq gateT t2_gateT_mem, t2_gateApp1_unitary_eq hadamard t2_hadamard_mem]
    have hpow : (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) ^ 4 =
        (gateT ^ 4).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
      rw [pow_succ, pow_succ, pow_succ, pow_one,
          pow_succ, pow_succ, pow_succ, pow_one,
          ← t2_submatrix1_mul, ← t2_submatrix1_mul, ← t2_submatrix1_mul]
    rw [hpow, t2_gateT_pow_4, ← t2_submatrix1_mul]
  rw [hu, t2_embedOp_submatrix1]
  rfl

private def t2_cnotFun {n : ℕ} (a t : Fin n) (x : Qubits n) : Qubits n :=
  fun k => if k = t then xor (x t) (x a) else x k

private theorem t2_cnotFun_invol {n : ℕ} (a t : Fin n) (hat : a ≠ t) (x : Qubits n) :
    t2_cnotFun a t (t2_cnotFun a t x) = x := by
  funext k
  by_cases hkt : k = t
  · subst hkt; simp [t2_cnotFun, hat]
  · simp [t2_cnotFun, hkt]

private theorem t2_embedOp_cnotApp_apply {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) (z x : Qubits n) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires z x =
      if z = t2_cnotFun a t x then 1 else 0 := by
  change (if ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
    then (if z a = x a ∧ z t = xor (x t) (x a) then (1 : ℂ) else 0) else 0) =
    if z = t2_cnotFun a t x then 1 else 0
  have hc : (∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k) ∧
      (z a = x a ∧ z t = xor (x t) (x a)) ↔ z = t2_cnotFun a t x := by
    constructor
    · rintro ⟨hk, ha, ht⟩
      funext k
      by_cases hkt : k = t
      · subst hkt; simp [t2_cnotFun, ht]
      · by_cases hka : k = a
        · subst hka; simp [t2_cnotFun, hat, ha]
        · have hnot : k ∉ Set.range ![a, t] := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hka hi.symm
            · exact hkt hi.symm
          simp [t2_cnotFun, hkt, hk k hnot]
    · intro hz
      subst hz
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hkt : k ≠ t := fun h => hk ⟨1, by simp [h]⟩
        simp [t2_cnotFun, hkt]
      · simp [t2_cnotFun, hat]
      · simp [t2_cnotFun]
  by_cases h1 : ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
  · rw [if_pos h1]
    by_cases h2 : z a = x a ∧ z t = xor (x t) (x a)
    · rw [if_pos h2, if_pos (hc.1 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg (fun h3 => h2 (hc.2 h3).2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (hc.2 h3).1)]

private theorem t2_stateInjection_kraus_apply {N : ℕ} (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank)
    (b : Bool) (M : Matrix Bool Bool ℂ) (y x : Qubits N) :
    ((Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
      AdaptiveCircuit.proj w_bank b *
      embedOp (cnotApp t2_cnot_mem_cliffordT w_targ w_bank hne).gate.mat
        (cnotApp t2_cnot_mem_cliffordT w_targ w_bank hne).wires) y x =
      if x = t2_setWire w_bank (xor b (y w_targ)) y then M (y w_bank) b else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ z : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
        AdaptiveCircuit.proj w_bank b) y z =
        if (∀ a : Fin N, a ≠ w_bank → y a = z a) ∧ z w_bank = b then M (y w_bank) b else 0 := by
    intro z
    rw [Matrix.mul_apply]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Fintype.sum_eq_single z (fun z' hz' => by simp [hz'])]
    by_cases hzw : z w_bank = b
    · simp [hzw]
    · simp [hzw]
  simp_rw [h1, t2_embedOp_cnotApp_apply]
  rw [Fintype.sum_eq_single (t2_cnotFun w_targ w_bank x) (fun z hz => by simp [hz])]
  simp only [↓reduceIte, mul_one]
  have heq : ((∀ a : Fin N, a ≠ w_bank → y a = t2_cnotFun w_targ w_bank x a) ∧
      t2_cnotFun w_targ w_bank x w_bank = b) ↔
      x = t2_setWire w_bank (xor b (y w_targ)) y := by
    constructor
    · rintro ⟨ha, hb⟩
      funext a
      by_cases hab : a = w_bank
      · subst hab
        simp only [t2_cnotFun, ↓reduceIte] at hb
        have hwt : y w_targ = x w_targ := by simpa [t2_cnotFun, hne] using ha w_targ hne
        rw [t2_setWire_self, ← hb, hwt]
        cases hx1 : x a <;> cases hx2 : x w_targ <;> simp
      · rw [t2_setWire_of_ne hab]
        have := ha a hab
        simpa [t2_cnotFun, hab] using this.symm
    · intro hx
      subst hx
      refine ⟨?_, ?_⟩
      · intro a ha
        simp [t2_cnotFun, ha, t2_setWire_of_ne ha]
      · simp only [t2_cnotFun, ↓reduceIte, t2_setWire_self, t2_setWire_of_ne hne]
        cases b <;> cases y w_targ <;> decide
  by_cases hcond : (∀ a : Fin N, a ≠ w_bank → y a = t2_cnotFun w_targ w_bank x a) ∧
      t2_cnotFun w_targ w_bank x w_bank = b
  · rw [if_pos hcond, if_pos (heq.1 hcond)]
  · rw [if_neg hcond, if_neg (fun h => hcond (heq.2 h))]

private theorem t2_hadamard_col_false (a : Bool) :
    hadamard a false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [hadamard]

private theorem t2_pauliZ_hadamard_col_true (a : Bool) :
    (pauliZ * hadamard) a true = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [pauliZ, hadamard, Matrix.mul_apply]

private theorem t2_stateInjection_step :
    ∃ (resetFalse resetTrue : Circuit CliffordT 1),
      resetFalse.size ≤ 1 ∧ resetTrue.size ≤ 5 ∧
      ∀ (N m_ref : ℕ) (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank) (θ : ℝ)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        t2_HasPureWire w_bank (resourceVec θ) σ →
        let w1_bank : Fin 1 ↪ Fin N := ⟨fun _ => w_bank, fun i j _ => Subsingleton.elim i j⟩
        let g_cnot := cnotApp t2_cnot_mem_cliffordT w_targ w_bank hne
        let σ_cnot := t2_unitConj (embedOp g_cnot.gate.mat g_cnot.wires) σ
        let P (b : Bool) := AdaptiveCircuit.proj w_bank b
        t2_unitConj (embedOp resetFalse.unitary w1_bank)
            (t2_unitConj (P false) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t2_unitConj (t2_rotOnWire θ w_targ)
              (t2_traceAndSetWire w_bank plusVec σ) ∧
        t2_unitConj (embedOp resetTrue.unitary w1_bank)
            (t2_unitConj (P true) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t2_unitConj (t2_rotOnWire (-θ) w_targ)
              (t2_traceAndSetWire w_bank plusVec σ) := by
  refine ⟨t2_resetFalseCirc, t2_resetTrueCirc, t2_resetFalseCirc_size, t2_resetTrueCirc_size, ?_⟩
  intro N m_ref w_targ w_bank hne θ σ h_pure
  dsimp only
  rw [t2_unitConj_mul, t2_unitConj_mul, t2_unitConj_mul, t2_unitConj_mul]
  rw [t2_resetFalseCirc_unitary_embed, t2_resetTrueCirc_unitary_embed]
  have h2_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne0]
    rw [hsq]
    norm_num
  constructor
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [t2_unitConj_apply, Matrix.smul_apply, smul_eq_mul, t2_unitConj_apply]
    simp_rw [t2_stateInjection_kraus_apply w_targ w_bank hne false hadamard]
    rw [Fintype.sum_eq_single (t2_setWire w_bank (y₁ w_targ) y₁) (fun x₁ hx₁ => by simp [hx₁])]
    rw [Fintype.sum_eq_single (t2_setWire w_bank (y₂ w_targ) y₂) (fun x₂ hx₂ => by simp [hx₂])]
    simp only [Bool.false_xor, ↓reduceIte, t2_hadamard_col_false]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [t2_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [t2_rotOnWire_apply, hx₂.symm])]
    simp only [t2_rotOnWire_apply, ↓reduceIte, t2_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire_idem, t2_setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      intro a
      cases a <;> simp [t2_resourceVec_false, t2_resourceVec_true, rot]
      ring
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      have hs := congrArg star (hrv (y₂ w_targ))
      simp only [star_mul'] at hs
      have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp [Complex.conj_ofReal]
      rw [hstar_half] at hs
      rw [mul_comm ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ _, hs]
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
            resourceVec θ (y₁ w_targ) * star (resourceVec θ (y₂ w_targ))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
            (resourceVec θ (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ))) := by
              rw [hstar_half]; ring
      _ = (∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot θ (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot θ (y₂ w_targ) (y₂ w_targ))) := by
              rw [← h2_inv, hstar_half]; ring
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [t2_unitConj_apply, Matrix.smul_apply, smul_eq_mul, t2_unitConj_apply]
    simp_rw [t2_stateInjection_kraus_apply w_targ w_bank hne true (pauliZ * hadamard)]
    rw [Fintype.sum_eq_single (t2_setWire w_bank (xor true (y₁ w_targ)) y₁)
      (fun x₁ hx₁ => by simp only [Bool.true_xor] at hx₁ ⊢; simp [hx₁])]
    rw [Fintype.sum_eq_single (t2_setWire w_bank (xor true (y₂ w_targ)) y₂)
      (fun x₂ hx₂ => by simp only [Bool.true_xor] at hx₂ ⊢; simp [hx₂])]
    simp only [↓reduceIte, t2_pauliZ_hadamard_col_true]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [t2_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [t2_rotOnWire_apply, hx₂.symm])]
    simp only [t2_rotOnWire_apply, ↓reduceIte, t2_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire_idem, t2_setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ (xor true a) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          Complex.exp ((θ : ℂ) * Complex.I) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
      intro a
      cases a <;> simp [t2_resourceVec_false, t2_resourceVec_true, rot]
      · ring
      · rw [Complex.exp_neg]
        have hne_exp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hne_exp]
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ := congrArg star (hrv (y₂ w_targ))
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    have hexp_star : Complex.exp ((θ : ℂ) * Complex.I) *
        star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      change Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
            resourceVec θ (xor true (y₁ w_targ)) * star (resourceVec θ (xor true (y₂ w_targ)))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
            (resourceVec θ (xor true (y₁ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (resourceVec θ (xor true (y₂ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              simp only [star_mul', hstar_half]; ring
      _ = (Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I))) *
            (∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₂ w_targ) (y₂ w_targ) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
              simp only [star_mul']
              ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot (-θ) (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, t2_setWire w_bank b y₁) (r₂, t2_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot (-θ) (y₂ w_targ) (y₂ w_targ))) := by
              rw [hexp_star, one_mul, ← h2_inv]
              simp only [star_mul', hstar_half]
              ring

/-! ### Phase-halving split: Toffoli synthesis and splitting `phaseHalving` -/

private noncomputable def t2_hGate3 (q : Fin 3) : GateApp CliffordT 3 :=
  app1 hadamard t2_hadamard_mem q

private noncomputable def t2_tGate3 (q : Fin 3) : GateApp CliffordT 3 :=
  app1 gateT t2_gateT_mem q

private def t2_cnotGate3 (a t : Fin 3) (hat : a ≠ t) : GateApp CliffordT 3 :=
  cnotApp t2_cnot_mem_cliffordT a t hat

private noncomputable def t2_midCircuit : Circuit CliffordT 3 :=
  [t2_tGate3 0, t2_tGate3 1, t2_tGate3 2, t2_cnotGate3 0 1 (by decide)] ++
    List.replicate 7 (t2_tGate3 1) ++
    [t2_cnotGate3 2 1 (by decide), t2_tGate3 1, t2_cnotGate3 0 2 (by decide)] ++
    List.replicate 7 (t2_tGate3 2) ++
    [t2_cnotGate3 0 1 (by decide)] ++
    List.replicate 7 (t2_tGate3 1) ++
    [t2_cnotGate3 0 2 (by decide), t2_cnotGate3 2 1 (by decide)]

private noncomputable def t2_toffoliCircuit : Circuit CliffordT 3 :=
  [t2_hGate3 2] ++ t2_midCircuit ++ [t2_hGate3 2]

private theorem t2_toffoliCircuit_size : t2_toffoliCircuit.size = 33 := by
  simp [t2_toffoliCircuit, t2_midCircuit, Circuit.size]

private noncomputable def t2_ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private theorem t2_ω_pow_4 : t2_ω ^ 4 = -1 := by
  dsimp [t2_ω]
  rw [← Complex.exp_nat_mul]
  have h : ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private theorem t2_ω_pow_8 : t2_ω ^ 8 = 1 := by
  calc
    t2_ω ^ 8 = (t2_ω ^ 4) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [t2_ω_pow_4]
    _ = 1 := by norm_num

private theorem t2_ω_pow_mod_8 (k : ℕ) : t2_ω ^ k = t2_ω ^ (k % 8) := by
  have h := Nat.div_add_mod k 8
  conv_lhs => rw [← h, pow_add, pow_mul, t2_ω_pow_8, one_pow, one_mul]

private theorem t2_embedOp_app1 {S : Set Gate} {n : ℕ} (M : Matrix Bool Bool ℂ)
    (h : Gate.ofMatrix1 M ∈ S) (q : Fin n) :
    embedOp (app1 M h q).gate.mat (app1 M h q).wires =
      Matrix.of fun y z => if ∀ a : Fin n, a ≠ q → y a = z a then M (y q) (z q) else 0 := by
  ext y z
  change (if ∀ a : Fin n, a ∉ Set.range (fun _ : Fin 1 => q) → y a = z a
    then M (y q) (z q) else 0) = _
  have hr : ∀ a : Fin n, (a ∉ Set.range (fun _ : Fin 1 => q)) ↔ a ≠ q := by
    intro a; simp
  simp only [hr, Matrix.of_apply]

private theorem t2_embedOp_tGate {n : ℕ} (q : Fin n) (h : Gate.ofMatrix1 gateT ∈ CliffordT) :
    embedOp (app1 gateT h q).gate.mat (app1 gateT h q).wires =
      Matrix.diagonal (fun x : Qubits n => t2_ω ^ (if x q then 1 else 0)) := by
  rw [t2_embedOp_app1]
  ext y z
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz
    simp only [ne_eq, implies_true, ↓reduceIte, gateT, Matrix.diagonal_apply]
    cases y q <;> simp [t2_ω]
  · rw [if_neg hyz]
    split_ifs with h1
    · simp only [gateT, Matrix.diagonal_apply]
      have hq : y q ≠ z q := by
        intro hq
        apply hyz
        funext a
        by_cases ha : a = q
        · subst ha; exact hq
        · exact h1 a ha
      exact if_neg hq
    · rfl

private theorem t2_diag_ω_pow {n : ℕ} (f : Qubits n → ℕ) (k : ℕ) :
    (Matrix.diagonal (fun x => t2_ω ^ f x)) ^ k = Matrix.diagonal (fun x => t2_ω ^ (k * f x)) := by
  rw [Matrix.diagonal_pow]
  congr 1
  funext x
  simp only [Pi.pow_apply, ← pow_mul, mul_comm]

private def t2_permMatrix {α : Type*} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

private theorem t2_permMatrix_id {α : Type*} [DecidableEq α] :
    t2_permMatrix (id : α → α) = 1 := by
  ext y z
  simp [t2_permMatrix, Matrix.one_apply]

private theorem t2_permMatrix_mul_permMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → α) :
    t2_permMatrix f * t2_permMatrix g = t2_permMatrix (f ∘ g) := by
  ext y z
  simp [t2_permMatrix, Matrix.mul_apply]

private theorem t2_permMatrix_cnot_mul_diag_mul {n : ℕ} (a t : Fin n) (hat : a ≠ t)
    (d : Qubits n → ℂ) (X : Matrix (Qubits n) (Qubits n) ℂ) :
    t2_permMatrix (t2_cnotFun a t) * (Matrix.diagonal d * X) =
      Matrix.diagonal (fun x => d (t2_cnotFun a t x)) * (t2_permMatrix (t2_cnotFun a t) * X) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  ext y z
  simp only [t2_permMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hyz : y = t2_cnotFun a t z <;> simp [hyz, t2_cnotFun_invol a t hat z]

private theorem t2_diag_mul_diag_mul {α : Type*} [Fintype α] [DecidableEq α]
    (d₁ d₂ : α → ℂ) (X : Matrix α α ℂ) :
    Matrix.diagonal d₁ * (Matrix.diagonal d₂ * X) =
      Matrix.diagonal (fun x => d₁ x * d₂ x) * X := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

private theorem t2_embedOp_cnotApp {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires =
      t2_permMatrix (t2_cnotFun a t) := by
  ext y z
  rw [t2_embedOp_cnotApp_apply h a t hat]
  rfl

private theorem t2_midCircuit_unitary :
    t2_midCircuit.unitary =
      Matrix.diagonal (fun x : Qubits 3 => if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) := by
  have hunit : t2_midCircuit.unitary = t2_midCircuit.unitary * t2_permMatrix id := by
    rw [t2_permMatrix_id, Matrix.mul_one]
  rw [hunit, t2_midCircuit]
  simp only [t2_unitary_append, t2_unitary_cons, t2_unitary_nil, t2_unitary_replicate, one_mul]
  simp only [t2_tGate3, t2_cnotGate3, t2_embedOp_tGate, t2_diag_ω_pow, t2_embedOp_cnotApp]
  simp only [Matrix.mul_assoc,
    t2_permMatrix_cnot_mul_diag_mul (0 : Fin 3) 1 (by decide),
    t2_permMatrix_cnot_mul_diag_mul (2 : Fin 3) 1 (by decide),
    t2_permMatrix_cnot_mul_diag_mul (0 : Fin 3) 2 (by decide),
    t2_diag_mul_diag_mul]
  simp only [t2_permMatrix_mul_permMatrix]
  have hid : (t2_cnotFun (2 : Fin 3) 1 ∘ t2_cnotFun 0 2 ∘ t2_cnotFun 0 1 ∘ t2_cnotFun 0 2 ∘
      t2_cnotFun 2 1 ∘ t2_cnotFun 0 1 ∘ id : Qubits 3 → Qubits 3) = id := by
    funext x k
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [t2_cnotFun, h0, h1, h2]
  rw [hid, t2_permMatrix_id, Matrix.mul_one]
  congr 1
  funext x
  simp only [← pow_add]
  rw [t2_ω_pow_mod_8,
    show (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) =
      t2_ω ^ (if x 0 && x 1 && x 2 then 4 else 0) by
        by_cases h0 : x 0 && x 1 && x 2 <;> simp [h0, t2_ω_pow_4]]
  congr 1
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [t2_cnotFun, h0, h1, h2]

private theorem t2_hadamard_pauliZ_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext a b
  cases a <;> cases b <;>
    simp [hadamard, pauliZ, pauliX, Matrix.mul_apply] <;>
    ring_nf <;> field_simp <;> simp [h2]

private theorem t2_hGate3_2_apply (y x : Qubits 3) :
    embedOp (t2_hGate3 2).gate.mat (t2_hGate3 2).wires y x =
      if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0 := by
  rw [t2_hGate3, t2_embedOp_app1, Matrix.of_apply]
  have hr : (∀ a : Fin 3, a ≠ 2 → y a = x a) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide)⟩
    · intro ⟨h0, h1⟩ a ha
      fin_cases a
      · exact h0
      · exact h1
      · exact absurd rfl ha
  simp only [hr]

private theorem t2_mul_diag_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (d : α → ℂ) (y z : α) :
    (A * Matrix.diagonal d * B) y z = ∑ x : α, A y x * d x * B x z := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private def t2_qubits3Equiv : Qubits 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem t2_sum_qubits3 (f : Qubits 3 → ℂ) :
    (∑ x : Qubits 3, f x) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← Equiv.sum_comp t2_qubits3Equiv.symm]
  simp_rw [Fintype.sum_prod_type]
  rfl

private theorem t2_toffoliCircuit_unitary : t2_toffoliCircuit.unitary = toffoliMat := by
  rw [t2_toffoliCircuit, t2_unitary_append, t2_unitary_append, t2_unitary_cons, t2_unitary_nil, one_mul]
  rw [t2_midCircuit_unitary]
  ext y z
  rw [← Matrix.mul_assoc, t2_mul_diag_mul_apply]
  simp only [t2_hGate3_2_apply]
  by_cases hyz : y 0 = z 0 ∧ y 1 = z 1
  · have hsum : (∑ x : Qubits 3,
        (if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0) *
          (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) *
          (if x 0 = z 0 ∧ x 1 = z 1 then hadamard (x 2) (z 2) else 0)) =
        ∑ c : Bool, hadamard (y 2) c * (if z 0 && z 1 && c then (-1 : ℂ) else 1) *
          hadamard c (z 2) := by
      rw [t2_sum_qubits3]
      rw [Fintype.sum_eq_single (z 0) (fun a ha => by simp [hyz.1, ha.symm])]
      rw [Fintype.sum_eq_single (z 1) (fun b hb => by simp [hyz.2, hb.symm])]
      simp [hyz.1, hyz.2]
    rw [hsum]
    by_cases h01 : z 0 = true ∧ z 1 = true
    · simp only [h01.1, h01.2, Bool.true_and]
      have hzh : ∑ c : Bool, hadamard (y 2) c * (if c = true then (-1 : ℂ) else 1) *
          hadamard c (z 2) = (hadamard * pauliZ * hadamard) (y 2) (z 2) := by
        simp [Matrix.mul_apply, pauliZ]
      rw [hzh, t2_hadamard_pauliZ_hadamard]
      cases hy2 : y 2 <;> cases hz2 : z 2 <;>
        simp [pauliX, toffoliMat, hyz.1, hyz.2, h01.1, h01.2, hy2, hz2]
    · have hfalse : (z 0 && z 1) = false := by
        cases h0 : z 0 <;> cases h1 : z 1 <;> simp_all
      simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
      have hh : ∑ c : Bool, hadamard (y 2) c * hadamard c (z 2) =
          (hadamard * hadamard) (y 2) (z 2) := rfl
      rw [hh, hadamard_mul_self, Matrix.one_apply]
      simp [toffoliMat, hyz.1, hyz.2, hfalse]
  · have hzero : (∑ x : Qubits 3,
        (if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0) *
          (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) *
          (if x 0 = z 0 ∧ x 1 = z 1 then hadamard (x 2) (z 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases h1 : y 0 = x 0 ∧ y 1 = x 1
      · have h2 : ¬ (x 0 = z 0 ∧ x 1 = z 1) := fun h2 =>
          hyz ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul]
    rw [hzero]
    simp only [toffoliMat, Matrix.of_apply]
    rw [if_neg (fun h => hyz ⟨h.1, h.2.1⟩)]

private def t2_liftToffoliGateCT (g : GateApp CliffordT 3) : GateApp CliffordT 4 :=
  ⟨g.gate, g.mem, g.wires.trans toffoliWires⟩

private def t2_cT4_cliffordT (cT : Circuit CliffordT 3) : Circuit CliffordT 4 :=
  cT.map t2_liftToffoliGateCT

private theorem t2_cT4_cliffordT_unitary (cT : Circuit CliffordT 3) :
    (t2_cT4_cliffordT cT).unitary = embedOp cT.unitary toffoliWires := by
  induction cT with
  | nil => simp [t2_cT4_cliffordT, t2_unitary_nil, embedOp_one]
  | cons g cs ih =>
      dsimp only [t2_cT4_cliffordT]
      rw [List.map_cons, t2_unitary_cons]
      change (t2_cT4_cliffordT cs).unitary *
          embedOp (t2_liftToffoliGateCT g).gate.mat (t2_liftToffoliGateCT g).wires = _
      rw [ih]
      have hgate : embedOp (t2_liftToffoliGateCT g).gate.mat (t2_liftToffoliGateCT g).wires =
          embedOp (embedOp g.gate.mat g.wires) toffoliWires := by
        simpa [t2_liftToffoliGateCT] using (t2_embedOp_trans g.gate.mat g.wires toffoliWires).symm
      rw [hgate, ← t2_embedOp_mul, t2_unitary_cons]

private noncomputable def t2_half1Circ : Circuit CliffordT 4 :=
  [cnotApp t2_cnot_mem_cliffordT 1 0 (by decide),
   cnotApp t2_cnot_mem_cliffordT 2 0 (by decide),
   cnotApp t2_cnot_mem_cliffordT 0 1 (by decide),
   cnotApp t2_cnot_mem_cliffordT 0 2 (by decide)] ++
  t2_cT4_cliffordT t2_toffoliCircuit ++
  [cnotApp t2_cnot_mem_cliffordT 0 3 (by decide)]

private noncomputable def t2_half2Circ : Circuit CliffordT 4 :=
  [cnotApp t2_cnot_mem_cliffordT 0 3 (by decide)] ++
  t2_cT4_cliffordT t2_toffoliCircuit ++
  [cnotApp t2_cnot_mem_cliffordT 0 2 (by decide),
   cnotApp t2_cnot_mem_cliffordT 0 1 (by decide)]

private theorem t2_half1Circ_size : t2_half1Circ.size ≤ 38 := by
  simp only [t2_half1Circ, Circuit.size, List.length_append, List.length_cons,
    List.length_nil, t2_cT4_cliffordT, List.length_map]
  have hlen : t2_toffoliCircuit.length = 33 := t2_toffoliCircuit_size
  omega

private theorem t2_half2Circ_size : t2_half2Circ.size ≤ 36 := by
  simp only [t2_half2Circ, Circuit.size, List.length_append, List.length_cons,
    List.length_nil, t2_cT4_cliffordT, List.length_map]
  have hlen : t2_toffoliCircuit.length = 33 := t2_toffoliCircuit_size
  omega

private theorem t2_phaseHalving_split_unitary {N : ℕ} (w : Fin 4 ↪ Fin N) (θ : ℝ) :
    embedOp t2_half2Circ.unitary w * t2_rotOnWire (2 * θ) (w 3) * embedOp t2_half1Circ.unitary w =
      embedOp (phaseHalving θ).unitary w := by
  have hw3 : (⟨fun _ => w 3, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      (⟨fun _ => (3 : Fin 4), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 4).trans w := by
    ext i; rfl
  have hrot : t2_rotOnWire (2 * θ) (w 3) =
      embedOp (embedOp (Gate.ofMatrix1 (rot (2 * θ))).mat
        (⟨fun _ => (3 : Fin 4), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 4)) w := by
    unfold t2_rotOnWire
    change embedOp ((rot (2 * θ)).submatrix (fun b : Qubits 1 => b 0)
        (fun b : Qubits 1 => b 0))
      (⟨fun _ => w 3, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) = _
    rw [hw3]
    exact (t2_embedOp_trans ((rot (2 * θ)).submatrix (fun b : Qubits 1 => b 0)
      (fun b : Qubits 1 => b 0))
      (⟨fun _ => (3 : Fin 4), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 4) w).symm
  rw [hrot, ← t2_embedOp_mul, ← t2_embedOp_mul]
  congr 1
  dsimp only [t2_half1Circ, t2_half2Circ, phaseHalving]
  simp only [t2_unitary_append, t2_unitary_cons, t2_unitary_nil, one_mul, t2_cT4_cliffordT_unitary,
    t2_toffoliCircuit_unitary]
  simp only [Matrix.mul_assoc]
  rfl

private noncomputable def t2_patchWires {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k) :
    Qubits N :=
  fun a => if h : ∃ i : Fin k, w i = a then z (Classical.choose h) else y a

private theorem t2_patchWires_apply_w {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N) (z : Qubits k)
    (i : Fin k) : t2_patchWires w y z (w i) = z i := by
  have h : ∃ i' : Fin k, w i' = w i := ⟨i, rfl⟩
  simp only [t2_patchWires, h, ↓reduceDIte]
  exact congrArg z (w.injective (Classical.choose_spec h))

private theorem t2_patchWires_apply_not_mem {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N)
    (z : Qubits k) {a : Fin N} (ha : a ∉ Set.range w) :
    t2_patchWires w y z a = y a := by
  have hnot : ¬ ∃ i : Fin k, w i = a := fun ⟨i, hi⟩ => ha ⟨i, hi⟩
  simp [t2_patchWires, hnot]

private theorem t2_setWire_patchWires {k N : ℕ} (w : Fin k ↪ Fin N) (y : Qubits N)
    (z : Qubits k) (i : Fin k) (b : Bool) :
    t2_setWire (w i) b (t2_patchWires w y z) = t2_patchWires w y (t2_setWire i b z) := by
  funext a
  by_cases ha : a ∈ Set.range w
  · rcases ha with ⟨j, rfl⟩
    by_cases hij : j = i
    · subst hij; simp [t2_setWire_self, t2_patchWires_apply_w]
    · have hne : w j ≠ w i := fun h => hij (w.injective h)
      simp [t2_setWire_of_ne hne, t2_patchWires_apply_w, t2_setWire_of_ne hij]
  · have hne : a ≠ w i := fun h => ha ⟨i, h.symm⟩
    simp [t2_setWire_of_ne hne, t2_patchWires_apply_not_mem w y _ ha]

private theorem t2_sum_embedOp_mul {k N : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (w : Fin k ↪ Fin N) (y : Qubits N) (f : Qubits N → ℂ) :
    (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ z : Qubits k, M (y ∘ w) z * f (t2_patchWires w y z) := by
  have hfilt : (∑ x : Qubits N, embedOp M w y x * f x) =
      ∑ x ∈ Finset.univ.filter (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        M (y ∘ w) (x ∘ w) * f x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Qubits N => ∀ a : Fin N, a ∉ Set.range w → y a = x a)]
    have hzero : (∑ x ∈ Finset.univ.filter (fun x : Qubits N => ¬ ∀ a : Fin N, a ∉ Set.range w → y a = x a),
        embedOp M w y x * f x) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      dsimp only [embedOp, Matrix.of_apply]
      rw [if_neg hx, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl (fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    dsimp only [embedOp, Matrix.of_apply]
    rw [if_pos hx]
  rw [hfilt]
  refine Finset.sum_bij (fun x _ => x ∘ w)
    (fun _ _ => Finset.mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      funext a
      by_cases ha : a ∈ Set.range w
      · rcases ha with ⟨i, rfl⟩; exact congrFun h i
      · exact (hx₁ a ha).symm.trans (hx₂ a ha))
    (fun z _ => by
      refine ⟨t2_patchWires w y z, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        exact (t2_patchWires_apply_not_mem w y z ha).symm
      · funext i
        exact t2_patchWires_apply_w w y z i)
    (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hpx : t2_patchWires w y (x ∘ w) = x := by
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩; exact t2_patchWires_apply_w w y (x ∘ w) i
        · rw [t2_patchWires_apply_not_mem w y _ ha, hx a ha]
      rw [hpx])

private theorem t2_vec4_rot_basisVec_apply (θ : ℝ) (b₁ c : Bool) :
    (rot θ).mulVec (basisVec b₁) c = rot θ c c * basisVec b₁ c := by
  cases b₁ <;> cases c <;> simp [rot, basisVec, Matrix.mulVec, dotProduct]

private theorem t2_sum_factor_2 {ι₁ ι₂ κ₁ κ₂ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (S : κ₁ → κ₂ → ℂ) (A : ι₁ → κ₁ → ℂ) (B : ι₂ → κ₂ → ℂ) :
    (∑ x : ι₁, ∑ y : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂)) =
      ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * (∑ x : ι₁, A x k₁) * star (∑ y : ι₂, B y k₂) := by
  symm
  calc
    (∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * (∑ x : ι₁, A x k₁) * star (∑ y : ι₂, B y k₂))
      = ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ x : ι₁, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_congr rfl (fun k₂ _ => ?_))
          rw [star_sum, Finset.mul_sum]
          have hswap : (∑ i : ι₂, (S k₁ k₂ * ∑ x : ι₁, A x k₁) * star (B i k₂)) =
              ∑ i : ι₂, ∑ x : ι₁, S k₁ k₂ * A x k₁ * star (B i k₂) := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum, Finset.sum_mul]
          rw [hswap, Finset.sum_comm]
    _ = ∑ k₁ : κ₁, ∑ x : ι₁, ∑ k₂ : κ₂, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm)
    _ = ∑ x : ι₁, ∑ k₁ : κ₁, ∑ k₂ : κ₂, ∑ y : ι₂, S k₁ k₂ * A x k₁ * star (B y k₂) :=
          Finset.sum_comm
    _ = ∑ x : ι₁, ∑ k₁ : κ₁, ∑ y : ι₂, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun k₁ _ => Finset.sum_comm))
    _ = ∑ x : ι₁, ∑ y : ι₂, ∑ k₁ : κ₁, ∑ k₂ : κ₂, S k₁ k₂ * A x k₁ * star (B y k₂) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_comm)

private theorem t2_phaseHalving_split :
    ∃ (half1 half2 : Circuit CliffordT 4),
      half1.size ≤ 38 ∧ half2.size ≤ 36 ∧
      ∀ (N m_ref : ℕ) (w : Fin 4 ↪ Fin N) (θ : ℝ)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        t2_HasPureWire (w 0) (resourceVec θ) σ →
        t2_HasPureWire (w 2) plusVec σ →
        t2_HasPureWire (w 3) (basisVec false) σ →
        t2_unitConj (embedOp half2.unitary w)
          (t2_unitConj (t2_rotOnWire (2 * θ) (w 3))
            (t2_unitConj (embedOp half1.unitary w) σ)) =
          t2_unitConj (t2_rotOnWire θ (w 1))
            (t2_traceAndSetWire (w 2) (resourceVec θ) σ) := by
  refine ⟨t2_half1Circ, t2_half2Circ, t2_half1Circ_size, t2_half2Circ_size, ?_⟩
  intro N m_ref w θ σ h0 h2 h3
  rw [t2_unitConj_mul, t2_unitConj_mul, t2_phaseHalving_split_unitary]
  ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
  rw [t2_unitConj_apply, t2_unitConj_apply]
  let U := (phaseHalving θ).unitary
  have hlhs_z : (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
      embedOp U w y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (embedOp U w y₂ x₂)) =
      ∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4,
        U (y₁ ∘ w) z₁ * σ (r₁, t2_patchWires w y₁ z₁) (r₂, t2_patchWires w y₂ z₂) *
          star (U (y₂ ∘ w) z₂) := by
    have hinner : ∀ x₁ : Qubits N,
        (∑ x₂ : Qubits N, embedOp U w y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (embedOp U w y₂ x₂)) =
        embedOp U w y₁ x₁ *
          star (∑ x₂ : Qubits N, embedOp U w y₂ x₂ * star (σ (r₁, x₁) (r₂, x₂))) := by
      intro x₁
      simp only [star_sum, star_mul', star_star, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x₂ _ => by ring)
    simp_rw [hinner, t2_sum_embedOp_mul]
    refine Finset.sum_congr rfl (fun z₁ _ => ?_)
    simp only [star_sum, star_mul', star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z₂ _ => by ring)
  rw [hlhs_z]
  let S_σ : Bool → Bool → ℂ := fun b₁ b₁' =>
    ∑ b₀ : Bool, ∑ b₂ : Bool, ∑ b₃ : Bool,
      σ (r₁, t2_patchWires w y₁ ![b₀, b₁, b₂, b₃])
        (r₂, t2_patchWires w y₂ ![b₀, b₁', b₂, b₃])
  have hσ_expand : ∀ (z₁ z₂ : Qubits 4),
      σ (r₁, t2_patchWires w y₁ z₁) (r₂, t2_patchWires w y₂ z₂) =
        S_σ (z₁ 1) (z₂ 1) *
          (resourceVec θ (z₁ 0) * plusVec (z₁ 2) * basisVec false (z₁ 3)) *
          star (resourceVec θ (z₂ 0) * plusVec (z₂ 2) * basisVec false (z₂ 3)) := by
    intro z₁ z₂
    have step0 := congrFun (congrFun h0 (r₁, t2_patchWires w y₁ z₁)) (r₂, t2_patchWires w y₂ z₂)
    simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire_patchWires,
      t2_patchWires_apply_w] at step0
    rw [← step0]
    have step2 : ∀ b₀ : Bool,
        σ (r₁, t2_patchWires w y₁ (t2_setWire 0 b₀ z₁))
          (r₂, t2_patchWires w y₂ (t2_setWire 0 b₀ z₂)) =
        (∑ b₂ : Bool,
          σ (r₁, t2_patchWires w y₁ (t2_setWire 2 b₂ (t2_setWire 0 b₀ z₁)))
            (r₂, t2_patchWires w y₂ (t2_setWire 2 b₂ (t2_setWire 0 b₀ z₂)))) *
          plusVec (z₁ 2) * star (plusVec (z₂ 2)) := by
      intro b₀
      have s := congrFun (congrFun h2 (r₁, t2_patchWires w y₁ (t2_setWire 0 b₀ z₁)))
        (r₂, t2_patchWires w y₂ (t2_setWire 0 b₀ z₂))
      simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire_patchWires,
        t2_patchWires_apply_w, t2_setWire_of_ne (by decide : (2 : Fin 4) ≠ 0)] at s
      exact s.symm
    have step3 : ∀ b₀ b₂ : Bool,
        σ (r₁, t2_patchWires w y₁ (t2_setWire 2 b₂ (t2_setWire 0 b₀ z₁)))
          (r₂, t2_patchWires w y₂ (t2_setWire 2 b₂ (t2_setWire 0 b₀ z₂))) =
        (∑ b₃ : Bool,
          σ (r₁, t2_patchWires w y₁ ![b₀, z₁ 1, b₂, b₃])
            (r₂, t2_patchWires w y₂ ![b₀, z₂ 1, b₂, b₃])) *
          basisVec false (z₁ 3) * star (basisVec false (z₂ 3)) := by
      intro b₀ b₂
      have s := congrFun (congrFun h3 (r₁, t2_patchWires w y₁ (t2_setWire 2 b₂ (t2_setWire 0 b₀ z₁))))
        (r₂, t2_patchWires w y₂ (t2_setWire 2 b₂ (t2_setWire 0 b₀ z₂)))
      simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire_patchWires,
        t2_patchWires_apply_w, t2_setWire_of_ne (by decide : (3 : Fin 4) ≠ 2),
        t2_setWire_of_ne (by decide : (3 : Fin 4) ≠ 0)] at s
      have hvec : ∀ (z : Qubits 4) (b₃ : Bool),
          t2_setWire 3 b₃ (t2_setWire 2 b₂ (t2_setWire 0 b₀ z)) = ![b₀, z 1, b₂, b₃] := by
        intro z b₃
        funext i
        fin_cases i <;> simp [t2_setWire_self, t2_setWire_of_ne]
      simp_rw [hvec] at s
      exact s.symm
    simp_rw [step2, step3]
    dsimp only [S_σ]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b₀ _ =>
      Finset.sum_congr rfl (fun b₂ _ =>
        Finset.sum_congr rfl (fun b₃ _ => by simp only [star_mul']; ring)))
  have hlhs_expand :
      (∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4,
        U (y₁ ∘ w) z₁ * σ (r₁, t2_patchWires w y₁ z₁) (r₂, t2_patchWires w y₂ z₂) *
          star (U (y₂ ∘ w) z₂)) =
      ∑ z₁ : Qubits 4, ∑ z₂ : Qubits 4, ∑ b₁ : Bool, ∑ b₁' : Bool,
        S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁) *
          star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂) := by
    refine Finset.sum_congr rfl (fun z₁ _ => Finset.sum_congr rfl (fun z₂ _ => ?_))
    rw [hσ_expand z₁ z₂]
    have h1 : ∀ b₁' : Bool,
        (∑ b₁ : Bool, S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁)) =
        S_σ (z₁ 1) b₁' *
          (U (y₁ ∘ w) z₁ * (resourceVec θ (z₁ 0) * plusVec (z₁ 2) * basisVec false (z₁ 3))) := by
      intro b₁'
      rw [Fintype.sum_bool]
      cases hz : z₁ 1
      · simp [vec4, basisVec, hz]
      · simp [vec4, basisVec, hz]
    have h2' :
        (∑ b₁ : Bool, ∑ b₁' : Bool, S_σ b₁ b₁' *
          (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁) *
          star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂)) =
        ∑ b₁' : Bool,
          (∑ b₁ : Bool, S_σ b₁ b₁' *
            (U (y₁ ∘ w) z₁ * vec4 (resourceVec θ) (basisVec b₁) plusVec (basisVec false) z₁)) *
            star (U (y₂ ∘ w) z₂ * vec4 (resourceVec θ) (basisVec b₁') plusVec (basisVec false) z₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b₁' _ => (Finset.sum_mul _ _ _).symm)
    rw [h2']
    simp_rw [h1]
    rw [Fintype.sum_bool]
    cases hz : z₂ 1
    · simp only [vec4, basisVec, hz, Bool.false_eq_true, ↓reduceIte,
        mul_zero, zero_mul, star_zero, zero_add, mul_one, star_mul']
      ring
    · simp only [vec4, basisVec, hz, Bool.true_eq_false, ↓reduceIte,
        mul_zero, zero_mul, star_zero, add_zero, mul_one, star_mul']
      ring
  rw [hlhs_expand, t2_sum_factor_2]
  have hprop : ∀ b : Bool,
      (∑ z : Qubits 4, U (y₁ ∘ w) z * vec4 (resourceVec θ) (basisVec b) plusVec (basisVec false) z) =
        vec4 (resourceVec θ) ((rot θ).mulVec (basisVec b)) (resourceVec θ) (basisVec false) (y₁ ∘ w) :=
    fun b => congrFun (proposition_16 θ (basisVec b) plusVec) (y₁ ∘ w)
  have hprop2 : ∀ b : Bool,
      (∑ z : Qubits 4, U (y₂ ∘ w) z * vec4 (resourceVec θ) (basisVec b) plusVec (basisVec false) z) =
        vec4 (resourceVec θ) ((rot θ).mulVec (basisVec b)) (resourceVec θ) (basisVec false) (y₂ ∘ w) :=
    fun b => congrFun (proposition_16 θ (basisVec b) plusVec) (y₂ ∘ w)
  simp_rw [hprop, hprop2]
  rw [Fintype.sum_eq_single (y₁ (w 1)) (fun b₁ hb₁ => by
    simp [vec4, t2_vec4_rot_basisVec_apply, basisVec, hb₁.symm])]
  rw [Fintype.sum_eq_single (y₂ (w 1)) (fun b₁' hb₁' => by
    simp [vec4, t2_vec4_rot_basisVec_apply, basisVec, hb₁'.symm])]
  simp only [vec4, Function.comp_apply, t2_vec4_rot_basisVec_apply, basisVec, ↓reduceIte, mul_one]
  rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [t2_rotOnWire_apply, hx₁.symm])]
  rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [t2_rotOnWire_apply, hx₂.symm])]
  simp only [t2_rotOnWire_apply, ↓reduceIte, t2_traceAndSetWire, Matrix.of_apply]
  have hrhs_expand : ∀ b₂ : Bool,
      σ (r₁, t2_setWire (w 2) b₂ y₁) (r₂, t2_setWire (w 2) b₂ y₂) =
        (∑ b₀ : Bool, ∑ b₃ : Bool,
          σ (r₁, t2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
            (r₂, t2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃])) *
          (resourceVec θ (y₁ (w 0)) * basisVec false (y₁ (w 3))) *
          star (resourceVec θ (y₂ (w 0)) * basisVec false (y₂ (w 3))) := by
    intro b₂
    have step0 := congrFun (congrFun h0 (r₁, t2_setWire (w 2) b₂ y₁)) (r₂, t2_setWire (w 2) b₂ y₂)
    simp only [t2_traceAndSetWire, Matrix.of_apply,
      t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (0 : Fin 4) ≠ 2))] at step0
    rw [← step0]
    have step3 : ∀ b₀ : Bool,
        σ (r₁, t2_setWire (w 0) b₀ (t2_setWire (w 2) b₂ y₁))
          (r₂, t2_setWire (w 0) b₀ (t2_setWire (w 2) b₂ y₂)) =
        (∑ b₃ : Bool,
          σ (r₁, t2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
            (r₂, t2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃])) *
          basisVec false (y₁ (w 3)) * star (basisVec false (y₂ (w 3))) := by
      intro b₀
      have s := congrFun (congrFun h3 (r₁, t2_setWire (w 0) b₀ (t2_setWire (w 2) b₂ y₁)))
        (r₂, t2_setWire (w 0) b₀ (t2_setWire (w 2) b₂ y₂))
      simp only [t2_traceAndSetWire, Matrix.of_apply,
        t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (3 : Fin 4) ≠ 0)),
        t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (3 : Fin 4) ≠ 2))] at s
      have hpatch : ∀ (y : Qubits N) (b₃ : Bool),
          t2_setWire (w 3) b₃ (t2_setWire (w 0) b₀ (t2_setWire (w 2) b₂ y)) =
            t2_patchWires w y ![b₀, y (w 1), b₂, b₃] := by
        intro y b₃
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨i, rfl⟩
          rw [t2_patchWires_apply_w]
          fin_cases i
          · simp [t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (0 : Fin 4) ≠ 3)),
              t2_setWire_self]
          · simp [t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 3)),
              t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 0)),
              t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (1 : Fin 4) ≠ 2))]
          · simp [t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (2 : Fin 4) ≠ 3)),
              t2_setWire_of_ne (fun h => by exact absurd (w.injective h) (by decide : (2 : Fin 4) ≠ 0)),
              t2_setWire_self]
          · simp [t2_setWire_self]
        · have hne3 : a ≠ w 3 := fun h => ha ⟨3, h.symm⟩
          have hne0 : a ≠ w 0 := fun h => ha ⟨0, h.symm⟩
          have hne2 : a ≠ w 2 := fun h => ha ⟨2, h.symm⟩
          rw [t2_patchWires_apply_not_mem w y _ ha, t2_setWire_of_ne hne3, t2_setWire_of_ne hne0,
            t2_setWire_of_ne hne2]
      simp_rw [hpatch] at s
      exact s.symm
    simp_rw [step3]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b₀ _ => Finset.sum_congr rfl (fun b₃ _ => by
      simp only [star_mul']; ring))
  simp_rw [hrhs_expand]
  have hswap_sum :
      S_σ (y₁ (w 1)) (y₂ (w 1)) =
      ∑ b₂ : Bool, ∑ b₀ : Bool, ∑ b₃ : Bool,
        σ (r₁, t2_patchWires w y₁ ![b₀, y₁ (w 1), b₂, b₃])
          (r₂, t2_patchWires w y₂ ![b₀, y₂ (w 1), b₂, b₃]) :=
    Finset.sum_comm
  rw [hswap_sum]
  simp only [star_mul', ← Finset.sum_mul, basisVec]
  ring

/-! ### Part 2: Rotation Trace-Distance Bound and Dyadic Truncation -/

private theorem t2_norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hre : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      (((Real.cos θ - 1 : ℝ) : ℂ)) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]
    push_cast
    ring
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [hre, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.abs_sin_half θ
      have hsq1 : |Real.sin (θ / 2)| ^ 2 = (Real.sqrt ((1 - Real.cos θ) / 2)) ^ 2 :=
        congrArg (· ^ 2) h
      rw [sq_abs, Real.sq_sqrt (by linarith [Real.cos_le_one θ])] at hsq1
      linarith
    have hsc : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [hsc, sq_abs]
    linarith
  nlinarith [norm_nonneg (Complex.exp ((θ : ℂ) * Complex.I) - 1), abs_nonneg θ]

private theorem t2_kronecker_one_isUnitary {m n : ℕ} {U : Matrix (Qubits n) (Qubits n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ U) ∈ Matrix.unitaryGroup (Fin m × Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  change U * Uᴴ = 1 at hU
  change ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ U) * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ U)ᴴ = 1
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, mul_one, hU, Matrix.one_kronecker_one]

private theorem t2_rot_isUnitary (θ : ℝ) : (Gate.ofMatrix1 (rot θ)).IsUnitary :=
  t2_ofMatrix1_isUnitary (t2_rot_mem_unitary θ)

private theorem t2_rotOnWire_isUnitary {N : ℕ} (θ : ℝ) (q : Fin N) :
    t2_rotOnWire θ q ∈ Matrix.unitaryGroup (Qubits N) ℂ :=
  t2_embedOp_isUnitary (t2_rot_isUnitary θ) _

private theorem t2_rotOnWire_traceDist_le {m n : ℕ} (θ : ℝ) (q : Fin n)
    {ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.traceDist (t2_unitConj (t2_rotOnWire θ q) ρ) ρ ≤ 2 * |θ| := by
  let U := t2_rotOnWire θ q
  have hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ := t2_rotOnWire_isUnitary θ q
  let M₁ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ :=
    (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ U
  let M₂ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ := 1
  have hM₁ : M₁ ∈ Matrix.unitaryGroup (Fin m × Qubits n) ℂ :=
    t2_kronecker_one_isUnitary hU
  let Δ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ := t2_unitConj U ρ - ρ
  have hΔ_eq : Δ = M₁ * ρ * M₁ᴴ - M₂ * ρ * M₂ᴴ := by
    simp [Δ, M₁, M₂, t2_unitConj]
  have hΔ_herm : Δ.IsHermitian :=
    ((t2_isDensityOperator_conj_unitary hρ hM₁).1.isHermitian.sub hρ.1.isHermitian)
  obtain ⟨S_u, hS_u, hnorm⟩ := t2_traceNorm_eq_trace_unitary hΔ_herm
  unfold WildeQIT.traceDist
  change WildeQIT.traceNorm Δ ≤ 2 * |θ|
  rw [hnorm]
  let R := CFC.sqrt ρ
  have hR_nonneg : 0 ≤ R := CFC.sqrt_nonneg ρ
  have hR_herm : R.IsHermitian := (Matrix.LE.le.posSemidef hR_nonneg).isHermitian
  have hRR : R * R = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have hRRH : R * Rᴴ = ρ := by rw [hR_herm.eq, hRR]
  let A := (M₁ - M₂) * R
  let B₁ := M₁ * R
  let B₂ := M₂ * R
  have hΔ_fac : Δ = A * B₁ᴴ + B₂ * Aᴴ := by
    rw [hΔ_eq]
    dsimp [A, B₁, B₂]
    conv_lhs => rw [← hRRH]
    simp only [Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.conjTranspose_sub, Matrix.mul_assoc]
    abel
  have hF_R : (Matrix.trace (R * Rᴴ)).re = 1 := by
    rw [hRRH, hρ.2, Complex.one_re]
  have hM₁_iso : M₁ᴴ * M₁ = 1 := t2_unitary_conjTranspose_mul hM₁
  have hF_B₁ : (Matrix.trace (B₁ * B₁ᴴ)).re = 1 := by
    have h1 : Matrix.trace (B₁ * B₁ᴴ) = Matrix.trace (B₁ᴴ * B₁) := Matrix.trace_mul_comm _ _
    have h2 : B₁ᴴ * B₁ = Rᴴ * R := by
      dsimp [B₁]
      calc (M₁ * R)ᴴ * (M₁ * R) = Rᴴ * (M₁ᴴ * M₁) * R := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Rᴴ * R := by rw [hM₁_iso, Matrix.mul_one]
    rw [h1, h2, Matrix.trace_mul_comm, hF_R]
  have hF_B₂ : (Matrix.trace (B₂ * B₂ᴴ)).re = 1 := by
    dsimp [B₂, M₂]
    rw [Matrix.one_mul]; exact hF_R
  let c : ℂ := Complex.exp ((θ : ℂ) * Complex.I) - 1
  have hMdiff : M₁ - M₂ =
      Matrix.diagonal (fun p : Fin m × Qubits n => if p.2 q then c else 0) := by
    ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
    simp only [M₁, M₂, U, Matrix.sub_apply, Matrix.kronecker_apply, Matrix.one_apply,
      t2_rotOnWire_apply, Matrix.diagonal_apply]
    by_cases hi : i₁ = i₂ <;> by_cases hy : y₁ = y₂
    · subst hi; subst hy
      by_cases hyq : y₁ q = true
      · simp [rot, c, hyq]
      · have hfalse : y₁ q = false := Bool.eq_false_iff.mpr hyq
        simp [rot, c, hfalse]
    · simp [hi, hy]
    · simp [hi, hy]
    · simp [hi, hy]
  have hMdiff_sq : (M₁ - M₂)ᴴ * (M₁ - M₂) =
      Matrix.diagonal (fun p : Fin m × Qubits n =>
        if p.2 q then ((‖c‖ ^ 2 : ℝ) : ℂ) else 0) := by
    rw [hMdiff, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext p
    cases hp : p.2 q
    · simp
    · simp [hp, Complex.conj_mul', Complex.normSq_eq_norm_sq]
  have hF_A : (Matrix.trace (A * Aᴴ)).re ≤ |θ| ^ 2 := by
    have h1 : Matrix.trace (A * Aᴴ) = Matrix.trace (Aᴴ * A) := Matrix.trace_mul_comm _ _
    have h2 : Aᴴ * A = Rᴴ * ((M₁ - M₂)ᴴ * (M₁ - M₂)) * R := by
      dsimp [A]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have h3 : Matrix.trace (Rᴴ * ((M₁ - M₂)ᴴ * (M₁ - M₂)) * R) =
        Matrix.trace (((M₁ - M₂)ᴴ * (M₁ - M₂)) * ρ) := by
      calc Matrix.trace (Rᴴ * ((M₁ - M₂)ᴴ * (M₁ - M₂)) * R)
          = Matrix.trace (R * (Rᴴ * ((M₁ - M₂)ᴴ * (M₁ - M₂)))) := Matrix.trace_mul_comm _ _
        _ = Matrix.trace ((R * Rᴴ) * ((M₁ - M₂)ᴴ * (M₁ - M₂))) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (ρ * ((M₁ - M₂)ᴴ * (M₁ - M₂))) := by rw [hRRH]
        _ = Matrix.trace (((M₁ - M₂)ᴴ * (M₁ - M₂)) * ρ) := Matrix.trace_mul_comm _ _
    rw [h1, h2, h3, hMdiff_sq]
    have htr_diag : (Matrix.trace (Matrix.diagonal (fun p : Fin m × Qubits n =>
        if p.2 q then ((‖c‖ ^ 2 : ℝ) : ℂ) else 0) * ρ)).re =
        ∑ p : Fin m × Qubits n, (if p.2 q then ‖c‖ ^ 2 else 0) * (ρ p p).re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      cases p.2 q <;> simp [← Complex.ofReal_pow]
    rw [htr_diag]
    have hc_le : ‖c‖ ^ 2 ≤ |θ| ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (t2_norm_exp_ofReal_mul_I_sub_one_le θ) 2
    have hsum_le : ∑ p : Fin m × Qubits n, (if p.2 q then ‖c‖ ^ 2 else 0) * (ρ p p).re ≤
        ∑ p : Fin m × Qubits n, |θ| ^ 2 * (ρ p p).re := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hdiag_nonneg : 0 ≤ (ρ p p).re := (Complex.nonneg_iff.mp hρ.1.diag_nonneg).1
      refine mul_le_mul_of_nonneg_right ?_ hdiag_nonneg
      cases p.2 q
      · simp [sq_nonneg]
      · simpa using hc_le
    have htr_ρ : (∑ p : Fin m × Qubits n, (ρ p p).re) = 1 := by
      have h := congrArg Complex.re hρ.2
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using h
    rw [← Finset.mul_sum, htr_ρ, mul_one] at hsum_le
    exact hsum_le
  have hsqrt_A : Real.sqrt (Matrix.trace (A * Aᴴ)).re ≤ |θ| := by
    calc Real.sqrt (Matrix.trace (A * Aᴴ)).re
        ≤ Real.sqrt (|θ| ^ 2) := Real.sqrt_le_sqrt hF_A
      _ = |θ| := Real.sqrt_sq (abs_nonneg θ)
  have hterm1 : ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ ≤ |θ| := by
    calc ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖
        ≤ Real.sqrt (Matrix.trace ((S_u * A) * (S_u * A)ᴴ)).re *
            Real.sqrt (Matrix.trace (B₁ * B₁ᴴ)).re :=
            t2_frobenius_cauchy_schwarz (S_u * A) B₁
      _ = Real.sqrt (Matrix.trace (A * Aᴴ)).re * 1 := by
            rw [t2_trace_unitary_mul_frobenius hS_u, hF_B₁, Real.sqrt_one]
      _ ≤ |θ| := by rwa [mul_one]
  have hterm2 : ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ ≤ |θ| := by
    calc ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖
        ≤ Real.sqrt (Matrix.trace ((S_u * B₂) * (S_u * B₂)ᴴ)).re *
            Real.sqrt (Matrix.trace (A * Aᴴ)).re :=
            t2_frobenius_cauchy_schwarz (S_u * B₂) A
      _ = 1 * Real.sqrt (Matrix.trace (A * Aᴴ)).re := by
            rw [t2_trace_unitary_mul_frobenius hS_u, hF_B₂, Real.sqrt_one]
      _ ≤ |θ| := by rwa [one_mul]
  have htr_SΔ : Matrix.trace (S_u * Δ) =
      Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ) := by
    rw [hΔ_fac, Matrix.mul_add, Matrix.trace_add,
      ← Matrix.mul_assoc S_u A B₁ᴴ, ← Matrix.mul_assoc S_u B₂ Aᴴ]
  calc (Matrix.trace (S_u * Δ)).re
      ≤ ‖Matrix.trace (S_u * Δ)‖ := Complex.re_le_norm _
    _ = ‖Matrix.trace ((S_u * A) * B₁ᴴ) + Matrix.trace ((S_u * B₂) * Aᴴ)‖ := by rw [htr_SΔ]
    _ ≤ ‖Matrix.trace ((S_u * A) * B₁ᴴ)‖ + ‖Matrix.trace ((S_u * B₂) * Aᴴ)‖ := norm_add_le _ _
    _ ≤ |θ| + |θ| := add_le_add hterm1 hterm2
    _ = 2 * |θ| := by ring

private def truncDyadicGates (D : ℕ) : Set Gate :=
  CliffordT ∪ {g | ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ g = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j))}

private theorem truncDyadicGates_isUnitary (D : ℕ) :
    ∀ g ∈ truncDyadicGates D, g.IsUnitary := by
  rintro g (hg | ⟨j, _, _, rfl⟩)
  · exact t2_cliffordT_isUnitary g hg
  · exact t2_rot_isUnitary _

private noncomputable def truncA (D : ℕ) {n : ℕ} :
    AdaptiveCircuit dyadicGates n → AdaptiveCircuit (truncDyadicGates D) n
  | .done => .done
  | .measure q next => .measure q (fun out => truncA D (next out))
  | .gate g next =>
      letI := Classical.propDecidable
      if hg : g.gate ∈ CliffordT then
        .gate ⟨g.gate, Or.inl hg, g.wires⟩ (truncA D next)
      else
        have hdy : ∃ j : ℕ, 1 ≤ j ∧ g.gate = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j)) := by
          rcases g.mem with h | h
          · exact False.elim (hg h)
          · exact h
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        if hjD : j ≤ D then
          .gate ⟨g.gate, Or.inr ⟨j, hj.1, hjD, hj.2⟩, g.wires⟩ (truncA D next)
        else
          truncA D next

private theorem truncA_maxGates (D : ℕ) {n : ℕ} (A : AdaptiveCircuit dyadicGates n) :
    (truncA D A).maxGates ≤ A.maxGates := by
  induction A with
  | done => simp [truncA, AdaptiveCircuit.maxGates]
  | measure q next ih =>
      simp only [truncA, AdaptiveCircuit.maxGates]
      exact max_le (le_trans (ih false) (le_max_left _ _)) (le_trans (ih true) (le_max_right _ _))
  | gate g next ih =>
      dsimp only [truncA, AdaptiveCircuit.maxGates]
      split_ifs
      · simp only [AdaptiveCircuit.maxGates]; omega
      · simp only [AdaptiveCircuit.maxGates]; omega
      · exact le_trans ih (Nat.le_add_left _ _)

private theorem t2_channelRef_smul {S : Set Gate} {n : ℕ} (B : AdaptiveCircuit S n) (m : ℕ)
    (c : ℂ) (A : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    B.channelRef m (c • A) = c • B.channelRef m A := by
  dsimp only [AdaptiveCircuit.channelRef]
  have hsum : ∀ (l : List (Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ)),
      (l.map fun X => c • X).sum = c • l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]
  have h1 : (B.krausList.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * (c • A) *
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ) =
      (B.krausList.map fun K => c • (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * A *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ)) := by
    refine List.map_congr_left fun K _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1]
  have h2 : (B.krausList.map fun K => c • (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * A *
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ)).sum =
      c • (B.krausList.map fun K => ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * A *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum := by
    induction B.krausList with
    | nil => simp
    | cons K ks ih => simp only [List.map_cons, List.sum_cons, ih, smul_add]
  exact h2

private theorem t2_channelRef_gate {S : Set Gate} {n : ℕ}
    (g : GateApp S n) (k : AdaptiveCircuit S n) (m : ℕ)
    (ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (AdaptiveCircuit.gate g k).channelRef m ρ =
      k.channelRef m (t2_unitConj (embedOp g.gate.mat g.wires) ρ) := by
  dsimp only [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList, t2_unitConj]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left (fun K _ => ?_)
  dsimp only [Function.comp_apply]
  have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * embedOp g.gate.mat g.wires) =
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ embedOp g.gate.mat g.wires) := by
    rw [← Matrix.mul_kronecker_mul, one_mul]
  rw [h1, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem t2_channelRef_measure {S : Set Gate} {n : ℕ}
    (q : Fin n) (k : Bool → AdaptiveCircuit S n) (m : ℕ)
    (ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (AdaptiveCircuit.measure q k).channelRef m ρ =
      (k false).channelRef m (t2_unitConj (AdaptiveCircuit.proj q false) ρ) +
      (k true).channelRef m (t2_unitConj (AdaptiveCircuit.proj q true) ρ) := by
  dsimp only [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList, t2_unitConj]
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  congr 1
  · congr 1
    refine List.map_congr_left (fun K _ => ?_)
    dsimp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * AdaptiveCircuit.proj q false) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q false) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  · congr 1
    refine List.map_congr_left (fun K _ => ?_)
    dsimp only [Function.comp_apply]
    have h1 : (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (K * AdaptiveCircuit.proj q true) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ AdaptiveCircuit.proj q true) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

private theorem t2_isHermitian_real_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ((c : ℂ) • X).IsHermitian := by
  change ((c : ℂ) • X)ᴴ = (c : ℂ) • X
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX.eq]

private theorem t2_isDensityOperator_unitConj {N m_ref : ℕ}
    {U : Matrix (Qubits N) (Qubits N) ℂ} (hU : U ∈ Matrix.unitaryGroup (Qubits N) ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (t2_unitConj U σ) :=
  t2_isDensityOperator_conj_unitary hσ (t2_kronecker_one_isUnitary hU)

private theorem t2_isDensityOperator_channelRef {S : Set Gate} {n m : ℕ}
    (hS : ∀ g ∈ S, g.IsUnitary) (B : AdaptiveCircuit S n)
    {ρ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ}
    (hρ : WildeQIT.IsDensityOperator ρ) :
    WildeQIT.IsDensityOperator (B.channelRef m ρ) := by
  dsimp only [AdaptiveCircuit.channelRef]
  refine ⟨?_, ?_⟩
  · have hsum : ∀ (l : List (Matrix (Qubits n) (Qubits n) ℂ)),
        (l.map fun K =>
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * ρ *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum.PosSemidef := by
      intro l
      induction l with
      | nil => simpa using Matrix.PosSemidef.zero
      | cons K Ks ih =>
          simp only [List.map_cons, List.sum_cons]
          exact (hρ.1.mul_mul_conjTranspose_same _).add ih
    exact hsum B.krausList
  · have htr : ∀ (l : List (Matrix (Qubits n) (Qubits n) ℂ)),
        (l.map fun K =>
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * ρ *
            ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ).sum.trace =
        (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (l.map fun K => Kᴴ * K).sum) * ρ).trace := by
      intro l
      induction l with
      | nil => simp
      | cons K Ks ih =>
          simp only [List.map_cons, List.sum_cons, Matrix.trace_add, ih,
            Matrix.kronecker_add, Matrix.add_mul]
          congr 1
          rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
            ← Matrix.mul_kronecker_mul, one_mul]
    rw [htr B.krausList, t2_krausList_sum_conj_mul hS B, Matrix.one_kronecker_one, one_mul, hρ.2]

private theorem truncA_close (D : ℕ) {n : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : Real.pi / (2 : ℝ) ^ D ≤ δ) :
    ∀ (A : AdaptiveCircuit dyadicGates n) (m_ref : ℕ)
      (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ),
      WildeQIT.IsDensityOperator ρ →
      WildeQIT.traceDist ((truncA D A).channelRef m_ref ρ) (A.channelRef m_ref ρ) ≤
        (A.maxGates : ℝ) * δ
  | .done, m_ref, ρ, _ => by
      simp [truncA, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList,
        t2_traceDist_self, AdaptiveCircuit.maxGates]
  | .measure q next, m_ref, ρ, hρ => by
      dsimp only [truncA]
      rw [t2_channelRef_measure, t2_channelRef_measure]
      rcases t2_proj_decomp_density q hρ with
        ⟨pf, pt, ρf, ρt, hpf0, hpt0, hpft, hρf, hρt, hdecf, hdect⟩
      change t2_unitConj (AdaptiveCircuit.proj q false) ρ = (pf : ℂ) • ρf at hdecf
      change t2_unitConj (AdaptiveCircuit.proj q true) ρ = (pt : ℂ) • ρt at hdect
      rw [hdecf, hdect, t2_channelRef_smul, t2_channelRef_smul,
        t2_channelRef_smul, t2_channelRef_smul]
      have hsub :
          (((pf : ℂ) • (truncA D (next false)).channelRef m_ref ρf +
            (pt : ℂ) • (truncA D (next true)).channelRef m_ref ρt) -
           ((pf : ℂ) • (next false).channelRef m_ref ρf +
            (pt : ℂ) • (next true).channelRef m_ref ρt)) =
          (pf : ℂ) • ((truncA D (next false)).channelRef m_ref ρf -
            (next false).channelRef m_ref ρf) +
          (pt : ℂ) • ((truncA D (next true)).channelRef m_ref ρt -
            (next true).channelRef m_ref ρt) := by
        simp only [smul_sub]
        abel
      have hHermf : ((truncA D (next false)).channelRef m_ref ρf -
          (next false).channelRef m_ref ρf).IsHermitian :=
        (t2_channelRef_isHermitian _ hρf.1.isHermitian).sub
          (t2_channelRef_isHermitian _ hρf.1.isHermitian)
      have hHermt : ((truncA D (next true)).channelRef m_ref ρt -
          (next true).channelRef m_ref ρt).IsHermitian :=
        (t2_channelRef_isHermitian _ hρt.1.isHermitian).sub
          (t2_channelRef_isHermitian _ hρt.1.isHermitian)
      have ihf := truncA_close D hδ0 hδ (next false) m_ref ρf hρf
      have iht := truncA_close D hδ0 hδ (next true) m_ref ρt hρt
      have hmaxf : ((next false).maxGates : ℝ) * δ ≤
          ((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        exact_mod_cast le_max_left (next false).maxGates (next true).maxGates
      have hmaxt : ((next true).maxGates : ℝ) * δ ≤
          ((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ := by
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        exact_mod_cast le_max_right (next false).maxGates (next true).maxGates
      rw [WildeQIT.traceDist, hsub]
      have hadd := t2_traceNorm_add_le
        (t2_isHermitian_real_smul pf hHermf) (t2_isHermitian_real_smul pt hHermt)
      rw [t2_traceNorm_smul_of_nonneg hpf0 hHermf, t2_traceNorm_smul_of_nonneg hpt0 hHermt] at hadd
      calc WildeQIT.traceNorm
            ((pf : ℂ) • ((truncA D (next false)).channelRef m_ref ρf -
                (next false).channelRef m_ref ρf) +
              (pt : ℂ) • ((truncA D (next true)).channelRef m_ref ρt -
                (next true).channelRef m_ref ρt))
          ≤ pf * WildeQIT.traceNorm ((truncA D (next false)).channelRef m_ref ρf -
              (next false).channelRef m_ref ρf) +
            pt * WildeQIT.traceNorm ((truncA D (next true)).channelRef m_ref ρt -
              (next true).channelRef m_ref ρt) := hadd
        _ ≤ pf * (((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ) +
            pt * (((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (le_trans ihf hmaxf) hpf0)
              (mul_le_mul_of_nonneg_left (le_trans iht hmaxt) hpt0)
        _ = (pf + pt) * (((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ) := by ring
        _ = ((AdaptiveCircuit.measure q next).maxGates : ℝ) * δ := by rw [hpft, one_mul]
  | .gate g next, m_ref, ρ, hρ => by
      dsimp only [truncA]
      have hU_g : embedOp g.gate.mat g.wires ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
        t2_embedOp_isUnitary (t2_dyadicGates_isUnitary g.gate g.mem) g.wires
      let ρ' := t2_unitConj (embedOp g.gate.mat g.wires) ρ
      have hρ' : WildeQIT.IsDensityOperator ρ' := t2_isDensityOperator_unitConj hU_g hρ
      by_cases hg : g.gate ∈ CliffordT
      · rw [dif_pos hg, t2_channelRef_gate, t2_channelRef_gate]
        have ih := truncA_close D hδ0 hδ next m_ref ρ' hρ'
        refine le_trans ih ?_
        refine mul_le_mul_of_nonneg_right ?_ hδ0
        simp only [AdaptiveCircuit.maxGates]
        exact_mod_cast Nat.le_add_left next.maxGates 1
      · rw [dif_neg hg]
        have hdy : ∃ j : ℕ, 1 ≤ j ∧ g.gate = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j)) := by
          rcases g.mem with h | h
          · exact False.elim (hg h)
          · exact h
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        by_cases hjD : j ≤ D
        · rw [dif_pos hjD, t2_channelRef_gate, t2_channelRef_gate]
          have ih := truncA_close D hδ0 hδ next m_ref ρ' hρ'
          refine le_trans ih ?_
          refine mul_le_mul_of_nonneg_right ?_ hδ0
          simp only [AdaptiveCircuit.maxGates]
          exact_mod_cast Nat.le_add_left next.maxGates 1
        · rw [dif_neg hjD]
          have hj_gt : D + 1 ≤ j := by omega
          rw [t2_channelRef_gate]
          have hHerm1 : ((truncA D next).channelRef m_ref ρ).IsHermitian :=
            t2_channelRef_isHermitian _ hρ.1.isHermitian
          have hHerm2 : (next.channelRef m_ref ρ).IsHermitian :=
            t2_channelRef_isHermitian _ hρ.1.isHermitian
          have hHerm3 : (next.channelRef m_ref ρ').IsHermitian :=
            t2_channelRef_isHermitian _ hρ'.1.isHermitian
          have htri := t2_traceDist_triangle hHerm1 hHerm2 hHerm3
          have h1 := truncA_close D hδ0 hδ next m_ref ρ hρ
          have hcptp : WildeQIT.traceDist (next.channelRef m_ref ρ) (next.channelRef m_ref ρ') ≤
              WildeQIT.traceDist ρ ρ' :=
            t2_channelRef_cptp_traceDist_le t2_dyadicGates_isUnitary next
              hρ.1.isHermitian hρ'.1.isHermitian
          have hcomm : WildeQIT.traceDist ρ ρ' = WildeQIT.traceDist ρ' ρ := by
            unfold WildeQIT.traceDist
            rw [← t2_traceNorm_neg, neg_sub]
          let har : g.gate.arity = 1 := congrArg Gate.arity hj.2
          let q : Fin n := g.wires (Fin.cast har.symm 0)
          have hg_op : embedOp g.gate.mat g.wires = t2_rotOnWire (Real.pi / 2 ^ j) q := by
            rw [t2_embedOp_of_gate_eq hj.2 g.wires
              (⟨fun _ => q, fun i₁ i₂ _ => Subsingleton.elim (α := Fin 1) i₁ i₂⟩ : Fin 1 ↪ Fin n)
              (fun i => by rw [Fin.eq_zero i]; rfl)]
            rfl
          have hrot : WildeQIT.traceDist ρ' ρ ≤ 2 * |Real.pi / 2 ^ j| := by
            dsimp only [ρ']
            rw [hg_op]
            exact t2_rotOnWire_traceDist_le (Real.pi / 2 ^ j) q hρ
          have hangle : 2 * |Real.pi / 2 ^ j| ≤ δ := by
            have hnonneg : 0 ≤ Real.pi / (2 : ℝ) ^ j := by positivity
            rw [abs_of_nonneg hnonneg]
            have hpow : (2 : ℝ) ^ (D + 1) ≤ (2 : ℝ) ^ j :=
              pow_le_pow_right₀ (by norm_num) hj_gt
            have hdiv : Real.pi / (2 : ℝ) ^ j ≤ Real.pi / (2 : ℝ) ^ (D + 1) :=
              div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hpow
            have h2div : 2 * (Real.pi / (2 : ℝ) ^ (D + 1)) = Real.pi / (2 : ℝ) ^ D := by
              rw [pow_succ]; ring
            linarith
          have hadd : (next.maxGates : ℝ) * δ + δ =
              ((AdaptiveCircuit.gate g next).maxGates : ℝ) * δ := by
            simp only [AdaptiveCircuit.maxGates]
            push_cast; ring
          linarith

/-! ### Part 3: Ancilla Compression from `theorem_3` -/

private theorem cliffordT_arity_le_two : ∀ g ∈ CliffordT, g.arity ≤ 2 := by
  intro g hg
  rcases hg with rfl | rfl | rfl <;> decide

private def usedWires {N : ℕ} : Circuit CliffordT N → Finset (Fin N)
  | [] => ∅
  | g :: gs => Finset.univ.image g.wires ∪ usedWires gs

private theorem mem_usedWires_of_mem {N : ℕ} {c : Circuit CliffordT N} {g : GateApp CliffordT N}
    (hg : g ∈ c) (k : Fin g.gate.arity) : g.wires k ∈ usedWires c := by
  induction c with
  | nil => cases hg
  | cons a as ih =>
      simp only [List.mem_cons] at hg
      dsimp only [usedWires]
      rcases hg with rfl | hmem
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem g.wires (Finset.mem_univ k))
      · exact Finset.mem_union_right _ (ih hmem)

private theorem usedWires_card_le {N : ℕ} (c : Circuit CliffordT N) :
    (usedWires c).card ≤ 2 * c.size := by
  induction c with
  | nil => simp [usedWires, Circuit.size]
  | cons g gs ih =>
      simp only [usedWires, Circuit.size, List.length_cons]
      have h1 : (Finset.univ.image g.wires ∪ usedWires gs).card ≤
          (Finset.univ.image g.wires).card + (usedWires gs).card := Finset.card_union_le _ _
      have h2 : (Finset.univ.image g.wires).card ≤ Fintype.card (Fin g.gate.arity) :=
        Finset.card_image_le
      have h3 : Fintype.card (Fin g.gate.arity) = g.gate.arity := Fintype.card_fin _
      have h4 : g.gate.arity ≤ 2 := cliffordT_arity_le_two g.gate g.mem
      dsimp only [Circuit.size] at ih
      omega

private def usedAnc (d a_raw : ℕ) (c : Circuit CliffordT (d + a_raw)) : Finset (Fin a_raw) :=
  Finset.univ.filter (fun q => Fin.natAdd d q ∈ usedWires c)

private theorem usedAnc_card_le (d a_raw : ℕ) (c : Circuit CliffordT (d + a_raw)) :
    (usedAnc d a_raw c).card ≤ 2 * c.size := by
  have hsub : (usedAnc d a_raw c).image (Fin.natAdd d) ⊆ usedWires c := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    exact (Finset.mem_filter.mp hq).2
  have hcard : (usedAnc d a_raw c).card = ((usedAnc d a_raw c).image (Fin.natAdd d)).card :=
    (Finset.card_image_of_injective _ (Fin.natAdd_injective a_raw d)).symm
  rw [hcard]
  exact le_trans (Finset.card_le_card hsub) (usedWires_card_le c)

private noncomputable def pullbackWires {r A B : ℕ} (ι : Fin A ↪ Fin B) (w : Fin r ↪ Fin B)
    (hw : ∀ k : Fin r, w k ∈ Set.range ι) : Fin r ↪ Fin A where
  toFun k := Classical.choose (hw k)
  inj' k₁ k₂ h := w.injective (by
    have h1 : ι (Classical.choose (hw k₁)) = w k₁ := Classical.choose_spec (hw k₁)
    have h2 : ι (Classical.choose (hw k₂)) = w k₂ := Classical.choose_spec (hw k₂)
    have h' : Classical.choose (hw k₁) = Classical.choose (hw k₂) := h
    rw [← h1, ← h2, h'])

private theorem pullbackWires_trans {r A B : ℕ} (ι : Fin A ↪ Fin B) (w : Fin r ↪ Fin B)
    (hw : ∀ k : Fin r, w k ∈ Set.range ι) :
    (pullbackWires ι w hw).trans ι = w := by
  apply DFunLike.coe_injective
  funext k
  exact Classical.choose_spec (hw k)

private noncomputable def compressCircuit {A B : ℕ} (ι : Fin A ↪ Fin B) :
    (c : Circuit CliffordT B) → (∀ g ∈ c, ∀ k : Fin g.gate.arity, g.wires k ∈ Set.range ι) →
      Circuit CliffordT A
  | [], _ => []
  | g :: gs, hc =>
      ⟨g.gate, g.mem, pullbackWires ι g.wires (hc g List.mem_cons_self)⟩ ::
        compressCircuit ι gs (fun g' hg' => hc g' (List.mem_cons_of_mem g hg'))

private theorem compressCircuit_size {A B : ℕ} (ι : Fin A ↪ Fin B)
    (c : Circuit CliffordT B) (hc : ∀ g ∈ c, ∀ k : Fin g.gate.arity, g.wires k ∈ Set.range ι) :
    (compressCircuit ι c hc).size = c.size := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp only [compressCircuit, Circuit.size, List.length_cons]
      have h := ih (fun g' hg' => hc g' (List.mem_cons_of_mem g hg'))
      dsimp only [Circuit.size] at h
      omega

private theorem compressCircuit_map_trans {A B : ℕ} (ι : Fin A ↪ Fin B)
    (c : Circuit CliffordT B) (hc : ∀ g ∈ c, ∀ k : Fin g.gate.arity, g.wires k ∈ Set.range ι) :
    (compressCircuit ι c hc).map (fun g => (⟨g.gate, g.mem, g.wires.trans ι⟩ : GateApp CliffordT B)) = c := by
  induction c with
  | nil => rfl
  | cons g gs ih =>
      simp only [compressCircuit, List.map_cons]
      congr 1
      · rcases g with ⟨gt, hm, w⟩
        congr 1
        exact pullbackWires_trans ι w _
      · exact ih _

private theorem act_zeroKet_apply {N : ℕ} (M : Matrix (Qubits N) (Qubits N) ℂ) (y : Qubits N) :
    (act M (zeroKet N)).ofLp y = M y (fun _ => false) := by
  have h0 : ∀ x : Qubits N, (zeroKet N).ofLp x = if x = (fun _ => false) then 1 else 0 := by
    intro x
    simp [zeroKet, ket]
  simp only [act, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (fun _ : Fin N => false)]
  · rw [h0, if_pos rfl, mul_one]
  · intro x _ hx; rw [h0, if_neg hx, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem compress_theorem_3 (C₃ : ℝ)
    (h3 : ∀ n : ℕ, 1 ≤ n → ∃ (a : ℕ) (U : Circuit CliffordT (n + a)) (φ : ℝ),
      (U.size : ℝ) ≤ C₃ * n ∧
      ‖act U.unitary (zeroKet (n + a)) -
          Complex.exp ((φ : ℂ) * Complex.I) • padZero a (gradState n)‖ ≤ ((1 : ℝ) / 2) ^ n) :
    let C₃' := max C₃ 1
    1 ≤ C₃' ∧ ∀ d : ℕ, 1 ≤ d →
      ∃ (a_comp : ℕ) (U_comp : Circuit CliffordT (d + a_comp)) (φ : ℝ),
        (U_comp.size : ℝ) ≤ C₃' * d ∧
        a_comp ≤ 2 * U_comp.size ∧
        ‖act U_comp.unitary (zeroKet (d + a_comp)) -
            Complex.exp ((φ : ℂ) * Complex.I) • padZero a_comp (gradState d)‖ ≤ ((1 : ℝ) / 2) ^ d := by
  refine ⟨le_max_right C₃ 1, fun d hd => ?_⟩
  obtain ⟨a_raw, U_raw, φ, hU_size, hU_err⟩ := h3 d hd
  let used := usedAnc d a_raw U_raw
  let a_comp := used.card
  let e_used : used ≃ Fin a_comp := Fintype.equivFinOfCardEq (Fintype.card_coe used)
  let ι_anc : Fin a_comp ↪ Fin a_raw :=
    ⟨fun j => (e_used.symm j).1, fun j₁ j₂ h => e_used.symm.injective (Subtype.ext h)⟩
  let ι : Fin (d + a_comp) ↪ Fin (d + a_raw) :=
    ⟨Fin.addCases (Fin.castAdd a_raw) (fun j => Fin.natAdd d (ι_anc j)), by
      intro p₁ p₂ h
      induction p₁ using Fin.addCases with
      | left i₁ =>
          induction p₂ using Fin.addCases with
          | left i₂ =>
              simp only [Fin.addCases_left] at h
              exact congrArg (Fin.castAdd a_comp) (Fin.castAdd_injective d a_raw h)
          | right j₂ =>
              simp only [Fin.addCases_left, Fin.addCases_right] at h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              omega
      | right j₁ =>
          induction p₂ using Fin.addCases with
          | left i₂ =>
              simp only [Fin.addCases_left, Fin.addCases_right] at h
              have hv := congrArg Fin.val h
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
              omega
          | right j₂ =>
              simp only [Fin.addCases_right] at h
              exact congrArg (Fin.natAdd d) (ι_anc.injective (Fin.natAdd_injective a_raw d h))⟩
  have hι_left : ∀ i : Fin d, ι (Fin.castAdd a_comp i) = Fin.castAdd a_raw i := fun i => by
    change Fin.addCases (Fin.castAdd a_raw) (fun j => Fin.natAdd d (ι_anc j))
      (Fin.castAdd a_comp i) = Fin.castAdd a_raw i
    exact Fin.addCases_left i
  have hι_right : ∀ j : Fin a_comp, ι (Fin.natAdd d j) = Fin.natAdd d (ι_anc j) := fun j => by
    change Fin.addCases (Fin.castAdd a_raw) (fun j => Fin.natAdd d (ι_anc j))
      (Fin.natAdd d j) = Fin.natAdd d (ι_anc j)
    exact Fin.addCases_right j
  have hc_range : ∀ g ∈ U_raw, ∀ k : Fin g.gate.arity, g.wires k ∈ Set.range ι := by
    intro g hg k
    have hw := mem_usedWires_of_mem hg k
    induction hq : g.wires k using Fin.addCases with
    | left i =>
        refine ⟨Fin.castAdd a_comp i, ?_⟩
        exact hι_left i
    | right q =>
        have hq_mem : q ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ q, by rwa [← hq]⟩
        refine ⟨Fin.natAdd d (e_used ⟨q, hq_mem⟩), ?_⟩
        rw [hι_right]
        exact congrArg (Fin.natAdd d) (congrArg Subtype.val (e_used.symm_apply_apply ⟨q, hq_mem⟩))
  let U_comp := compressCircuit ι U_raw hc_range
  have hU_comp_size : U_comp.size = U_raw.size := compressCircuit_size ι U_raw hc_range
  have ha_comp_le : a_comp ≤ 2 * U_comp.size := by
    rw [hU_comp_size]
    exact usedAnc_card_le d a_raw U_raw
  have hU_raw_unitary : U_raw.unitary = embedOp U_comp.unitary ι := by
    conv_lhs => rw [← compressCircuit_map_trans ι U_raw hc_range]
    exact t2_liftCircuit_unitary ι U_comp
  let cphase : ℂ := Complex.exp ((φ : ℂ) * Complex.I)
  have hnorm_eq :
      ‖act U_comp.unitary (zeroKet (d + a_comp)) - cphase • padZero a_comp (gradState d)‖ =
      ‖act U_raw.unitary (zeroKet (d + a_raw)) - cphase • padZero a_raw (gradState d)‖ := by
    have hsq :
        ‖act U_comp.unitary (zeroKet (d + a_comp)) - cphase • padZero a_comp (gradState d)‖ ^ 2 =
        ‖act U_raw.unitary (zeroKet (d + a_raw)) - cphase • padZero a_raw (gradState d)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let P : Qubits (d + a_raw) → Prop := fun y => ∀ q : Fin (d + a_raw), q ∉ Set.range ι → y q = false
      letI : DecidablePred P := Classical.decPred P
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
      have hzero : (∑ y ∈ Finset.univ.filter (fun y => ¬ P y),
          ‖(act U_raw.unitary (zeroKet (d + a_raw)) - cphase • padZero a_raw (gradState d)).ofLp y‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun y hy => ?_
        have hnotP : ¬ P y := (Finset.mem_filter.mp hy).2
        simp only [P, not_forall] at hnotP
        rcases hnotP with ⟨q, hq_out, hqy⟩
        have hact0 : (act U_raw.unitary (zeroKet (d + a_raw))).ofLp y = 0 := by
          rw [act_zeroKet_apply, hU_raw_unitary]
          simp only [embedOp, Matrix.of_apply]
          rw [if_neg (fun h => hqy (h q hq_out))]
        have hpad0 : (padZero a_raw (gradState d)).ofLp y = 0 := by
          simp only [padZero]
          have hnot_anc : ¬ ∀ i : Fin a_raw, y (Fin.natAdd d i) = false := by
            intro hall
            induction q using Fin.addCases with
            | left i => exact hq_out ⟨Fin.castAdd a_comp i, hι_left i⟩
            | right j => exact hqy (hall j)
          rw [if_neg hnot_anc, mul_zero]
        simp [hact0, hpad0]
      rw [hzero, add_zero]
      symm
      refine Finset.sum_bij (fun y _ => y ∘ ι)
        (fun _ _ => Finset.mem_univ _)
        (fun y₁ hy₁ y₂ hy₂ h => by
          have hy₁' := (Finset.mem_filter.mp hy₁).2
          have hy₂' := (Finset.mem_filter.mp hy₂).2
          funext q
          by_cases hq : q ∈ Set.range ι
          · rcases hq with ⟨p, rfl⟩; exact congrFun h p
          · exact (hy₁' q hq).trans (hy₂' q hq).symm)
        (fun z _ => by
          let y : Qubits (d + a_raw) :=
            fun q => if h : ∃ p, ι p = q then z (Classical.choose h) else false
          refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => ?_⟩, ?_⟩
          · have hnot : ¬ ∃ p, ι p = q := by simpa [Set.mem_range] using hq
            simp [y, hnot]
          · funext p
            have hp : ∃ p', ι p' = ι p := ⟨p, rfl⟩
            simp only [Function.comp_apply, y, dif_pos hp]
            exact congrArg z (ι.injective (Classical.choose_spec hp)))
        (fun y hy => by
          have hy' := (Finset.mem_filter.mp hy).2
          have hact_eq : (act U_raw.unitary (zeroKet (d + a_raw))).ofLp y =
              (act U_comp.unitary (zeroKet (d + a_comp))).ofLp (y ∘ ι) := by
            rw [act_zeroKet_apply, act_zeroKet_apply, hU_raw_unitary]
            simp only [embedOp, Matrix.of_apply]
            rw [if_pos hy']
            rfl
          have hpad_eq : (padZero a_raw (gradState d)).ofLp y =
              (padZero a_comp (gradState d)).ofLp (y ∘ ι) := by
            simp only [padZero]
            have hdata : (fun i : Fin d => y (Fin.castAdd a_raw i)) =
                (fun i : Fin d => (y ∘ ι) (Fin.castAdd a_comp i)) := by
              funext i; simp [hι_left]
            have hiff : (∀ j : Fin a_raw, y (Fin.natAdd d j) = false) ↔
                (∀ k : Fin a_comp, (y ∘ ι) (Fin.natAdd d k) = false) := by
              constructor
              · intro h k; simp [hι_right, h]
              · intro h j
                by_cases hj : Fin.natAdd d j ∈ Set.range ι
                · rcases hj with ⟨p, hp⟩
                  induction p using Fin.addCases with
                  | left i =>
                      have hv := congrArg Fin.val hp
                      rw [hι_left] at hv
                      simp at hv
                      omega
                  | right k =>
                      simpa [hp] using h k
                · exact hy' (Fin.natAdd d j) hj
            rw [hdata, if_congr hiff rfl rfl]
          simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
            hact_eq, hpad_eq])
    nlinarith [norm_nonneg (act U_comp.unitary (zeroKet (d + a_comp)) - cphase • padZero a_comp (gradState d)),
      norm_nonneg (act U_raw.unitary (zeroKet (d + a_raw)) - cphase • padZero a_raw (gradState d))]
  refine ⟨a_comp, U_comp, φ, ?_, ha_comp_le, ?_⟩
  · rw [hU_comp_size]
    exact le_trans hU_size (mul_le_mul_of_nonneg_right (le_max_left C₃ 1) (Nat.cast_nonneg d))
  · rw [hnorm_eq]
    exact hU_err

/-! ### Part 4: Two-Copy Bank Preparation Circuit and Product State Properties -/

private def s3_copy1Emb (d a_comp : ℕ) : Fin (d + a_comp) ↪ Fin ((d + a_comp) + ((d + a_comp) + d)) :=
  ⟨Fin.castAdd ((d + a_comp) + d), Fin.castAdd_injective _ _⟩

private def s3_copy2Emb (d a_comp : ℕ) : Fin (d + a_comp) ↪ Fin ((d + a_comp) + ((d + a_comp) + d)) :=
  ⟨fun i => Fin.natAdd (d + a_comp) (Fin.castAdd d i), fun _ _ h =>
    Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ h)⟩

private def s3_scratchEmb (d a_comp : ℕ) : Fin d ↪ Fin ((d + a_comp) + ((d + a_comp) + d)) :=
  ⟨fun i => Fin.natAdd (d + a_comp) (Fin.natAdd (d + a_comp) i), fun _ _ h =>
    Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ h)⟩

@[simp] private lemma s3_copy1Emb_apply (d a_comp : ℕ) (i : Fin (d + a_comp)) :
    s3_copy1Emb d a_comp i = Fin.castAdd ((d + a_comp) + d) i := rfl

@[simp] private lemma s3_copy2Emb_apply (d a_comp : ℕ) (i : Fin (d + a_comp)) :
    s3_copy2Emb d a_comp i = Fin.natAdd (d + a_comp) (Fin.castAdd d i) := rfl

@[simp] private lemma s3_scratchEmb_apply (d a_comp : ℕ) (k : Fin d) :
    s3_scratchEmb d a_comp k = Fin.natAdd (d + a_comp) (Fin.natAdd (d + a_comp) k) := rfl

@[simp] private lemma s3_copy1Emb_val (d a_comp : ℕ) (i : Fin (d + a_comp)) :
    (s3_copy1Emb d a_comp i).val = i.val := rfl

@[simp] private lemma s3_copy2Emb_val (d a_comp : ℕ) (i : Fin (d + a_comp)) :
    (s3_copy2Emb d a_comp i).val = (d + a_comp) + i.val := rfl

@[simp] private lemma s3_scratchEmb_val (d a_comp : ℕ) (k : Fin d) :
    (s3_scratchEmb d a_comp k).val = (d + a_comp) + (d + a_comp) + k.val := by
  change (d + a_comp) + ((d + a_comp) + k.val) = (d + a_comp) + (d + a_comp) + k.val
  omega

private def s3_liftCircuit {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) : Circuit S n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans w⟩

private theorem s3_liftCircuit_size {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) : (s3_liftCircuit w c).size = c.size :=
  List.length_map _

private theorem s3_liftCircuit_unitary {S : Set Gate} {k n : ℕ} (w : Fin k ↪ Fin n)
    (c : Circuit S k) : (s3_liftCircuit w c).unitary = embedOp c.unitary w :=
  t2_liftCircuit_unitary w c

private noncomputable def s3_cPrep {d a_comp : ℕ} (U_comp : Circuit CliffordT (d + a_comp)) :
    Circuit CliffordT ((d + a_comp) + ((d + a_comp) + d)) :=
  s3_liftCircuit (s3_copy1Emb d a_comp) U_comp ++ s3_liftCircuit (s3_copy2Emb d a_comp) U_comp

private theorem s3_cPrep_size {d a_comp : ℕ} (U_comp : Circuit CliffordT (d + a_comp)) :
    (s3_cPrep U_comp).size = 2 * U_comp.size := by
  simp only [s3_cPrep, Circuit.size, List.length_append, s3_liftCircuit]
  simp only [List.length_map]
  omega

private noncomputable def s3_gradBankVec (d a_comp : ℕ) :
    Qubits ((d + a_comp) + ((d + a_comp) + d)) → ℂ :=
  fun z =>
    (padZero a_comp (gradState d)).ofLp (z ∘ s3_copy1Emb d a_comp) *
      (padZero a_comp (gradState d)).ofLp (z ∘ s3_copy2Emb d a_comp) *
      t2_ket0Anc d (z ∘ s3_scratchEmb d a_comp)

private theorem s3_embedOp_mulVec_factor {k N : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N)
    (g : Qubits k → ℂ) (h : Qubits N → ℂ)
    (hh : ∀ x y : Qubits N, (∀ a : Fin N, a ∉ Set.range w → x a = y a) → h x = h y)
    (y : Qubits N) :
    (embedOp M w).mulVec (fun x => g (x ∘ w) * h x) y = (M.mulVec g) (y ∘ w) * h y := by
  simp only [Matrix.mulVec, dotProduct]
  rw [t2_sum_embedOp_mul M w y (fun x => g (x ∘ w) * h x)]
  have hcomp : ∀ z : Qubits k, t2_patchWires w y z ∘ w = z := fun z =>
    funext fun i => t2_patchWires_apply_w w y z i
  have hh' : ∀ z : Qubits k, h (t2_patchWires w y z) = h y := fun z =>
    hh _ y (fun a ha => t2_patchWires_apply_not_mem w y z ha)
  simp_rw [hcomp, hh', ← mul_assoc]
  rw [← Finset.sum_mul]

private theorem s3_ket0Anc_eq_prod (d a_comp : ℕ)
    (z : Qubits ((d + a_comp) + ((d + a_comp) + d))) :
    t2_ket0Anc ((d + a_comp) + ((d + a_comp) + d)) z =
      t2_ket0Anc (d + a_comp) (z ∘ s3_copy1Emb d a_comp) *
        t2_ket0Anc (d + a_comp) (z ∘ s3_copy2Emb d a_comp) *
        t2_ket0Anc d (z ∘ s3_scratchEmb d a_comp) := by
  simp only [t2_ket0Anc]
  by_cases hz : z = fun _ => false
  · subst hz; simp
  · rw [if_neg hz]
    have hnot : ∃ q, z q ≠ false := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    rcases hnot with ⟨q, hq⟩
    have hq_case : q ∈ Set.range (s3_copy1Emb d a_comp) ∨
        q ∈ Set.range (s3_copy2Emb d a_comp) ∨ q ∈ Set.range (s3_scratchEmb d a_comp) := by
      induction q using Fin.addCases with
      | left i => exact Or.inl ⟨i, rfl⟩
      | right j =>
          induction j using Fin.addCases with
          | left i => exact Or.inr (Or.inl ⟨i, rfl⟩)
          | right k => exact Or.inr (Or.inr ⟨k, rfl⟩)
    rcases hq_case with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨k, rfl⟩
    · have hne : z ∘ s3_copy1Emb d a_comp ≠ fun _ => false :=
        fun h => hq (congrFun h i)
      rw [if_neg hne]; simp
    · have hne : z ∘ s3_copy2Emb d a_comp ≠ fun _ => false :=
        fun h => hq (congrFun h i)
      rw [if_neg hne]; simp
    · have hne : z ∘ s3_scratchEmb d a_comp ≠ fun _ => false :=
        fun h => hq (congrFun h k)
      rw [if_neg hne]; simp

private def s3_bankSplitEquiv (d a_comp : ℕ) :
    Qubits (d + a_comp) × Qubits (d + a_comp) × Qubits d ≃
      Qubits ((d + a_comp) + ((d + a_comp) + d)) where
  toFun p := Fin.append p.1 (Fin.append p.2.1 p.2.2)
  invFun z := (z ∘ s3_copy1Emb d a_comp, z ∘ s3_copy2Emb d a_comp, z ∘ s3_scratchEmb d a_comp)
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp only [Function.comp_apply, s3_copy1Emb_apply, Fin.append_left]
    · funext i
      simp only [Function.comp_apply, s3_copy2Emb_apply, Fin.append_right, Fin.append_left]
    · funext k
      simp only [Function.comp_apply, s3_scratchEmb_apply, Fin.append_right]
  right_inv z := by
    funext q
    induction q using Fin.addCases with
    | left i =>
        simp only [Fin.append_left, Function.comp_apply, s3_copy1Emb_apply]
    | right j =>
        induction j using Fin.addCases with
        | left i =>
            simp only [Fin.append_right, Fin.append_left, Function.comp_apply, s3_copy2Emb_apply]
        | right k =>
            simp only [Fin.append_right, Function.comp_apply, s3_scratchEmb_apply]

private theorem s3_padZero_eq_prod {d : ℕ} (a_comp : ℕ) (u : Qubits (d + a_comp)) :
    (padZero a_comp (gradState d)).ofLp u =
      (∏ j : Fin d, resourceVec (Real.pi / 2 ^ j.1) (u (Fin.castAdd a_comp j))) *
        (∏ k : Fin a_comp, basisVec false (u (Fin.natAdd d k))) := by
  simp only [padZero, gradState]
  congr 1
  by_cases h : ∀ k : Fin a_comp, u (Fin.natAdd d k) = false
  · rw [if_pos h]
    symm
    exact Finset.prod_eq_one fun k _ => by simp [basisVec, h k]
  · rw [if_neg h]
    push Not at h
    rcases h with ⟨k, hk⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [basisVec, hk])

private theorem s3_norm_sq_padZero_gradState (d a_comp : ℕ) :
    (∑ u : Qubits (d + a_comp), ‖(padZero a_comp (gradState d)).ofLp u‖ ^ 2) = 1 := by
  have heq : (∑ u : Qubits (d + a_comp), ‖(padZero a_comp (gradState d)).ofLp u‖ ^ 2) =
      ∑ u : Qubits (d + a_comp), ∏ q : Fin (d + a_comp),
        (Fin.addCases (motive := fun _ => Bool → ℝ)
          (fun j b => ‖resourceVec (Real.pi / 2 ^ j.1) b‖ ^ 2)
          (fun _ b => ‖basisVec false b‖ ^ 2)) q (u q) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [s3_padZero_eq_prod, norm_mul, mul_pow, norm_prod, norm_prod,
      ← Finset.prod_pow, ← Finset.prod_pow, Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      dsimp only; rw [Fin.addCases_left]
    · refine Finset.prod_congr rfl fun k _ => ?_
      dsimp only; rw [Fin.addCases_right]
  rw [heq, ← Fintype.prod_sum]
  refine Finset.prod_eq_one fun q _ => ?_
  induction q using Fin.addCases with
  | left j =>
      simp only [Fin.addCases_left, Fintype.sum_bool, add_comm]
      exact t2_norm_sq_resourceVec _
  | right k =>
      simp only [Fin.addCases_right, Fintype.sum_bool, add_comm]
      exact t2_norm_sq_basisVec false

private theorem s3_norm_sq_ket0Anc (N : ℕ) :
    (∑ z : Qubits N, ‖t2_ket0Anc N z‖ ^ 2) = 1 := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [t2_ket0Anc]
  · intro z _ hz; simp [t2_ket0Anc, hz]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem s3_norm_sq_gradBankVec (d a_comp : ℕ) :
    (∑ z : Qubits ((d + a_comp) + ((d + a_comp) + d)), ‖s3_gradBankVec d a_comp z‖ ^ 2) = 1 := by
  rw [← Fintype.sum_equiv (s3_bankSplitEquiv d a_comp)
    (fun p => ‖(padZero a_comp (gradState d)).ofLp p.1 *
      (padZero a_comp (gradState d)).ofLp p.2.1 * t2_ket0Anc d p.2.2‖ ^ 2)
    (fun z => ‖s3_gradBankVec d a_comp z‖ ^ 2)
    (fun p => by
      have h1 : s3_bankSplitEquiv d a_comp p ∘ s3_copy1Emb d a_comp = p.1 := by
        funext i; simp only [s3_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
          s3_copy1Emb_apply, Fin.append_left]
      have h2 : s3_bankSplitEquiv d a_comp p ∘ s3_copy2Emb d a_comp = p.2.1 := by
        funext i; simp only [s3_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
          s3_copy2Emb_apply, Fin.append_right, Fin.append_left]
      have h3 : s3_bankSplitEquiv d a_comp p ∘ s3_scratchEmb d a_comp = p.2.2 := by
        funext k; simp only [s3_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
          s3_scratchEmb_apply, Fin.append_right]
      simp [s3_gradBankVec, h1, h2, h3])]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hfac : ∀ p₁ p₂ : Qubits (d + a_comp),
      (∑ p₃ : Qubits d, ‖(padZero a_comp (gradState d)).ofLp p₁ *
        (padZero a_comp (gradState d)).ofLp p₂ * t2_ket0Anc d p₃‖ ^ 2) =
      ‖(padZero a_comp (gradState d)).ofLp p₁‖ ^ 2 *
        ‖(padZero a_comp (gradState d)).ofLp p₂‖ ^ 2 * (∑ p₃ : Qubits d, ‖t2_ket0Anc d p₃‖ ^ 2) := by
    intro p₁ p₂
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [norm_mul, norm_mul, mul_pow, mul_pow]
  simp_rw [hfac, s3_norm_sq_ket0Anc, mul_one, ← Finset.mul_sum, ← Finset.sum_mul,
    s3_norm_sq_padZero_gradState, one_mul]

private theorem s3_cPrep_mulVec_and_close {d a_comp : ℕ}
    (U_comp : Circuit CliffordT (d + a_comp)) (φ : ℝ)
    (h_err : ‖act U_comp.unitary (zeroKet (d + a_comp)) -
      Complex.exp ((φ : ℂ) * Complex.I) • padZero a_comp (gradState d)‖ ≤ ((1 : ℝ) / 2) ^ d) :
    let a := (d + a_comp) + ((d + a_comp) + d)
    (∑ z : Qubits a, ‖((s3_cPrep U_comp).unitary.mulVec (t2_ket0Anc a)) z‖ ^ 2) = 1 ∧
    Real.sqrt (∑ z : Qubits a,
      ‖Complex.exp ((-2 * φ : ℂ) * Complex.I) *
        ((s3_cPrep U_comp).unitary.mulVec (t2_ket0Anc a)) z -
        s3_gradBankVec d a_comp z‖ ^ 2) ≤ 2 * ((1 : ℝ) / 2) ^ d := by
  let a_copy := d + a_comp
  let a := a_copy + (a_copy + d)
  let ψ₁ : Qubits a_copy → ℂ := (act U_comp.unitary (zeroKet a_copy)).ofLp
  have h0_copy : (zeroKet a_copy).ofLp = t2_ket0Anc a_copy := by
    funext z; simp [zeroKet, ket, t2_ket0Anc]
  have hψ₁_eq : ψ₁ = U_comp.unitary.mulVec (t2_ket0Anc a_copy) := by
    dsimp only [ψ₁, act]; rw [h0_copy]
  have hU_unit : U_comp.unitary ∈ Matrix.unitaryGroup (Qubits a_copy) ℂ :=
    t2_circuit_unitary_mem_unitary t2_cliffordT_isUnitary U_comp
  have hψ₁_norm : (∑ u : Qubits a_copy, ‖ψ₁ u‖ ^ 2) = 1 := by
    have h1 : ‖act U_comp.unitary (zeroKet a_copy)‖ = 1 := by
      rw [act_norm_of_mem_unitaryGroup hU_unit]
      simp [zeroKet, ket]
    have h2 : ‖act U_comp.unitary (zeroKet a_copy)‖ ^ 2 = 1 := by rw [h1, one_pow]
    simpa [ψ₁, EuclideanSpace.norm_sq_eq] using h2
  have hprep_unit : (s3_cPrep U_comp).unitary ∈ Matrix.unitaryGroup (Qubits a) ℂ :=
    t2_circuit_unitary_mem_unitary t2_cliffordT_isUnitary (s3_cPrep U_comp)
  have hnorm_prep : (∑ z : Qubits a, ‖((s3_cPrep U_comp).unitary.mulVec (t2_ket0Anc a)) z‖ ^ 2) = 1 := by
    let ψ₀ : EuclideanSpace ℂ (Qubits a) := zeroKet a
    have hψ₀_eq : ψ₀.ofLp = t2_ket0Anc a := by
      funext z; simp [ψ₀, zeroKet, ket, t2_ket0Anc]
    have h1 : ‖act (s3_cPrep U_comp).unitary ψ₀‖ ^ 2 = 1 := by
      rw [act_norm_of_mem_unitaryGroup hprep_unit]
      simp [ψ₀, zeroKet, ket]
    simpa [act, hψ₀_eq, EuclideanSpace.norm_sq_eq] using h1
  have hmulVec_eq : ∀ z : Qubits a,
      ((s3_cPrep U_comp).unitary.mulVec (t2_ket0Anc a)) z =
        ψ₁ (z ∘ s3_copy1Emb d a_comp) * ψ₁ (z ∘ s3_copy2Emb d a_comp) *
          t2_ket0Anc d (z ∘ s3_scratchEmb d a_comp) := by
    intro z
    have hcu : (s3_cPrep U_comp).unitary =
        embedOp U_comp.unitary (s3_copy2Emb d a_comp) *
          embedOp U_comp.unitary (s3_copy1Emb d a_comp) := by
      dsimp only [s3_cPrep]
      rw [t2_unitary_append, s3_liftCircuit_unitary, s3_liftCircuit_unitary]
    rw [hcu, ← Matrix.mulVec_mulVec]
    have hket : t2_ket0Anc a = fun x =>
        t2_ket0Anc a_copy (x ∘ s3_copy1Emb d a_comp) *
          (t2_ket0Anc a_copy (x ∘ s3_copy2Emb d a_comp) *
            t2_ket0Anc d (x ∘ s3_scratchEmb d a_comp)) := by
      funext x
      rw [s3_ket0Anc_eq_prod d a_comp x]
      ring
    have hstep1 : ∀ x : Qubits a,
        (embedOp U_comp.unitary (s3_copy1Emb d a_comp)).mulVec (t2_ket0Anc a) x =
          ψ₁ (x ∘ s3_copy1Emb d a_comp) *
            (t2_ket0Anc a_copy (x ∘ s3_copy2Emb d a_comp) *
              t2_ket0Anc d (x ∘ s3_scratchEmb d a_comp)) := by
      intro x
      rw [hket, s3_embedOp_mulVec_factor U_comp.unitary (s3_copy1Emb d a_comp) (t2_ket0Anc a_copy)
        (fun w => t2_ket0Anc a_copy (w ∘ s3_copy2Emb d a_comp) * t2_ket0Anc d (w ∘ s3_scratchEmb d a_comp))
        (fun w₁ w₂ hw => by
          have h2 : w₁ ∘ s3_copy2Emb d a_comp = w₂ ∘ s3_copy2Emb d a_comp := by
            funext i; apply hw
            rintro ⟨j, hj⟩
            have hv := congrArg Fin.val hj
            simp only [s3_copy1Emb_val, s3_copy2Emb_val] at hv
            have hjlt := j.2; omega
          have h3 : w₁ ∘ s3_scratchEmb d a_comp = w₂ ∘ s3_scratchEmb d a_comp := by
            funext k; apply hw
            rintro ⟨j, hj⟩
            have hv := congrArg Fin.val hj
            simp only [s3_copy1Emb_val, s3_scratchEmb_val] at hv
            have hjlt := j.2; omega
          rw [h2, h3])]
      rw [hψ₁_eq]
    have h1_fun : (embedOp U_comp.unitary (s3_copy1Emb d a_comp)).mulVec (t2_ket0Anc a) =
        fun x => t2_ket0Anc a_copy (x ∘ s3_copy2Emb d a_comp) *
          (ψ₁ (x ∘ s3_copy1Emb d a_comp) * t2_ket0Anc d (x ∘ s3_scratchEmb d a_comp)) := by
      funext x; rw [hstep1 x]; ring
    rw [h1_fun, s3_embedOp_mulVec_factor U_comp.unitary (s3_copy2Emb d a_comp) (t2_ket0Anc a_copy)
      (fun w => ψ₁ (w ∘ s3_copy1Emb d a_comp) * t2_ket0Anc d (w ∘ s3_scratchEmb d a_comp))
      (fun w₁ w₂ hw => by
        have h1 : w₁ ∘ s3_copy1Emb d a_comp = w₂ ∘ s3_copy1Emb d a_comp := by
          funext i; apply hw
          rintro ⟨j, hj⟩
          have hv := congrArg Fin.val hj
          simp only [s3_copy1Emb_val, s3_copy2Emb_val] at hv
          have hilt := i.2; omega
        have h3 : w₁ ∘ s3_scratchEmb d a_comp = w₂ ∘ s3_scratchEmb d a_comp := by
          funext k; apply hw
          rintro ⟨j, hj⟩
          have hv := congrArg Fin.val hj
          simp only [s3_copy2Emb_val, s3_scratchEmb_val] at hv
          have hjlt := j.2; omega
        rw [h1, h3])]
    rw [hψ₁_eq]
    ring
  refine ⟨hnorm_prep, ?_⟩
  let phase : ℂ := Complex.exp ((-φ : ℂ) * Complex.I)
  have hphase_norm : ‖phase‖ = 1 := by
    simpa [phase] using Complex.norm_exp_ofReal_mul_I (-φ)
  have hphase_sq : Complex.exp ((-2 * φ : ℂ) * Complex.I) = phase * phase := by
    dsimp [phase]
    rw [← Complex.exp_add]
    congr 1; push_cast; ring
  let ψ₁' : Qubits a_copy → ℂ := fun u => phase * ψ₁ u
  let χ_id : Qubits a_copy → ℂ := (padZero a_comp (gradState d)).ofLp
  have hdiff_single : Real.sqrt (∑ u : Qubits a_copy, ‖ψ₁' u - χ_id u‖ ^ 2) ≤ ((1 : ℝ) / 2) ^ d := by
    have hmul : ∀ u : Qubits a_copy,
        ψ₁' u - χ_id u = phase * (ψ₁ u - Complex.exp ((φ : ℂ) * Complex.I) * χ_id u) := by
      intro u
      have h1 : phase * Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
        dsimp [phase]
        rw [← Complex.exp_add]
        simp
      calc ψ₁' u - χ_id u = phase * ψ₁ u - (phase * Complex.exp ((φ : ℂ) * Complex.I)) * χ_id u := by
            rw [h1, one_mul]
        _ = phase * (ψ₁ u - Complex.exp ((φ : ℂ) * Complex.I) * χ_id u) := by ring
    simp_rw [hmul, norm_mul, hphase_norm, one_mul]
    simpa [EuclideanSpace.norm_eq, ψ₁, χ_id] using h_err
  have hψ₁'_norm : (∑ u : Qubits a_copy, ‖ψ₁' u‖ ^ 2) = 1 := by
    simpa [ψ₁', norm_mul, hphase_norm, one_mul] using hψ₁_norm
  have hχ_id_norm : (∑ u : Qubits a_copy, ‖χ_id u‖ ^ 2) = 1 := s3_norm_sq_padZero_gradState d a_comp
  have hsum_split :
      (∑ z : Qubits a,
        ‖Complex.exp ((-2 * φ : ℂ) * Complex.I) *
          ((s3_cPrep U_comp).unitary.mulVec (t2_ket0Anc a)) z -
          s3_gradBankVec d a_comp z‖ ^ 2) =
      ∑ p₁ : Qubits a_copy, ∑ p₂ : Qubits a_copy,
        ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2 := by
    rw [← Fintype.sum_equiv (s3_bankSplitEquiv d a_comp)
      (fun p => ‖(ψ₁' p.1 * ψ₁' p.2.1 - χ_id p.1 * χ_id p.2.1) * t2_ket0Anc d p.2.2‖ ^ 2)
      (fun z => ‖Complex.exp ((-2 * φ : ℂ) * Complex.I) *
        ((s3_cPrep U_comp).unitary.mulVec (t2_ket0Anc a)) z - s3_gradBankVec d a_comp z‖ ^ 2)
      (fun p => by
        have h1 : s3_bankSplitEquiv d a_comp p ∘ s3_copy1Emb d a_comp = p.1 := by
          funext i; simp only [s3_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
            s3_copy1Emb_apply, Fin.append_left]
        have h2 : s3_bankSplitEquiv d a_comp p ∘ s3_copy2Emb d a_comp = p.2.1 := by
          funext i; simp only [s3_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
            s3_copy2Emb_apply, Fin.append_right, Fin.append_left]
        have h3 : s3_bankSplitEquiv d a_comp p ∘ s3_scratchEmb d a_comp = p.2.2 := by
          funext k; simp only [s3_bankSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply,
            s3_scratchEmb_apply, Fin.append_right]
        rw [hmulVec_eq, s3_gradBankVec, h1, h2, h3, hphase_sq]
        congr 1; congr 1
        dsimp only [ψ₁', χ_id]
        ring)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
    have hfactor : ∀ p₃ : Qubits d,
        ‖(ψ₁' p₁ * ψ₁' p₂ - χ_id p₁ * χ_id p₂) * t2_ket0Anc d p₃‖ ^ 2 =
        ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2 * ‖t2_ket0Anc d p₃‖ ^ 2 := by
      intro p₃
      rw [norm_mul, mul_pow]
      congr 2; ring
    simp_rw [hfactor, ← Finset.mul_sum, s3_norm_sq_ket0Anc, mul_one]
  rw [hsum_split]
  let v₁ : EuclideanSpace ℂ (Qubits a_copy × Qubits a_copy) :=
    WithLp.toLp 2 fun p => (ψ₁' p.1 - χ_id p.1) * ψ₁' p.2
  let v₂ : EuclideanSpace ℂ (Qubits a_copy × Qubits a_copy) :=
    WithLp.toLp 2 fun p => χ_id p.1 * (ψ₁' p.2 - χ_id p.2)
  have hnorm_v : Real.sqrt (∑ p₁ : Qubits a_copy, ∑ p₂ : Qubits a_copy,
      ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2) = ‖v₁ + v₂‖ := by
    have hsum_eq : (∑ p₁ : Qubits a_copy, ∑ p₂ : Qubits a_copy,
        ‖(ψ₁' p₁ - χ_id p₁) * ψ₁' p₂ + χ_id p₁ * (ψ₁' p₂ - χ_id p₂)‖ ^ 2) =
        ∑ p : Qubits a_copy × Qubits a_copy, ‖(v₁ + v₂).ofLp p‖ ^ 2 := by
      rw [Fintype.sum_prod_type]; rfl
    rw [hsum_eq, ← EuclideanSpace.norm_sq_eq (v₁ + v₂), Real.sqrt_sq (norm_nonneg _)]
  have hv₁ : ‖v₁‖ ≤ ((1 : ℝ) / 2) ^ d := by
    have hsq : ‖v₁‖ ^ 2 = (∑ p₁ : Qubits a_copy, ‖ψ₁' p₁ - χ_id p₁‖ ^ 2) *
        (∑ p₂ : Qubits a_copy, ‖ψ₁' p₂‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by simp [v₁, mul_pow]
    rw [hψ₁'_norm, mul_one] at hsq
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg v₁)] at hrt
    rw [hrt]; exact hdiff_single
  have hv₂ : ‖v₂‖ ≤ ((1 : ℝ) / 2) ^ d := by
    have hsq : ‖v₂‖ ^ 2 = (∑ p₁ : Qubits a_copy, ‖χ_id p₁‖ ^ 2) *
        (∑ p₂ : Qubits a_copy, ‖ψ₁' p₂ - χ_id p₂‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ => by simp [v₂, mul_pow]
    rw [hχ_id_norm, one_mul] at hsq
    have hrt := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg v₂)] at hrt
    rw [hrt]; exact hdiff_single
  rw [hnorm_v]
  calc ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le v₁ v₂
    _ ≤ ((1 : ℝ) / 2) ^ d + ((1 : ℝ) / 2) ^ d := add_le_add hv₁ hv₂
    _ = 2 * ((1 : ℝ) / 2) ^ d := by ring

/-! ### Part 5: Compiling `AdaptiveCircuit (truncDyadicGates D) n` into `CliffordT` -/

private abbrev s3_N (n d a_comp : ℕ) : ℕ := n + ((d + a_comp) + ((d + a_comp) + d))

private def s3_dataWire (n d a_comp : ℕ) (q : Fin n) : Fin (s3_N n d a_comp) :=
  Fin.castAdd ((d + a_comp) + ((d + a_comp) + d)) q

private def s3_dataWireEmb (n d a_comp : ℕ) : Fin n ↪ Fin (s3_N n d a_comp) :=
  ⟨s3_dataWire n d a_comp, Fin.castAdd_injective _ _⟩

private def s3_catWire (n d a_comp : ℕ) (v : Fin d) : Fin (s3_N n d a_comp) :=
  Fin.natAdd n (s3_copy1Emb d a_comp (Fin.castAdd a_comp v))

private def s3_spareWire (n d a_comp : ℕ) (v : Fin d) : Fin (s3_N n d a_comp) :=
  Fin.natAdd n (s3_copy2Emb d a_comp (Fin.castAdd a_comp v))

private def s3_scratchWire (n d a_comp : ℕ) (t : Fin d) : Fin (s3_N n d a_comp) :=
  Fin.natAdd n (s3_scratchEmb d a_comp t)

private theorem s3_catWire_inj (n d a_comp : ℕ) {u v : Fin d} :
    s3_catWire n d a_comp u = s3_catWire n d a_comp v ↔ u = v := by
  simp [Fin.ext_iff, s3_catWire, s3_copy1Emb_val]

private theorem s3_spareWire_inj (n d a_comp : ℕ) {u v : Fin d} :
    s3_spareWire n d a_comp u = s3_spareWire n d a_comp v ↔ u = v := by
  simp [Fin.ext_iff, s3_spareWire, s3_copy2Emb_val]

private theorem s3_scratchWire_inj (n d a_comp : ℕ) {t₁ t₂ : Fin d} :
    s3_scratchWire n d a_comp t₁ = s3_scratchWire n d a_comp t₂ ↔ t₁ = t₂ := by
  simp [Fin.ext_iff, s3_scratchWire, s3_scratchEmb_val]

private theorem s3_catWire_ne_spareWire (n d a_comp : ℕ) (u v : Fin d) :
    s3_catWire n d a_comp u ≠ s3_spareWire n d a_comp v := by
  have hu := u.2
  simp [Fin.ext_iff, s3_catWire, s3_spareWire, s3_copy1Emb_val, s3_copy2Emb_val]
  omega

private theorem s3_catWire_ne_scratchWire (n d a_comp : ℕ) (u t : Fin d) :
    s3_catWire n d a_comp u ≠ s3_scratchWire n d a_comp t := by
  have hu := u.2
  simp [Fin.ext_iff, s3_catWire, s3_scratchWire, s3_copy1Emb_val, s3_scratchEmb_val]
  omega

private theorem s3_spareWire_ne_scratchWire (n d a_comp : ℕ) (u t : Fin d) :
    s3_spareWire n d a_comp u ≠ s3_scratchWire n d a_comp t := by
  have hu := u.2
  simp [Fin.ext_iff, s3_spareWire, s3_scratchWire, s3_copy2Emb_val, s3_scratchEmb_val]
  omega

private theorem s3_dataWire_ne_catWire (n d a_comp : ℕ) (q : Fin n) (u : Fin d) :
    s3_dataWire n d a_comp q ≠ s3_catWire n d a_comp u := by
  simp [Fin.ext_iff, s3_dataWire, s3_catWire, s3_copy1Emb]
  omega

private theorem s3_dataWire_ne_spareWire (n d a_comp : ℕ) (q : Fin n) (u : Fin d) :
    s3_dataWire n d a_comp q ≠ s3_spareWire n d a_comp u := by
  simp [Fin.ext_iff, s3_dataWire, s3_spareWire, s3_copy2Emb]
  omega

private theorem s3_dataWire_ne_scratchWire (n d a_comp : ℕ) (q : Fin n) (t : Fin d) :
    s3_dataWire n d a_comp q ≠ s3_scratchWire n d a_comp t := by
  simp [Fin.ext_iff, s3_dataWire, s3_scratchWire, s3_scratchEmb]
  omega

private noncomputable def s3_θ (s : ℕ) : ℝ := Real.pi / 2 ^ s

private theorem s3_two_mul_θ_succ (s : ℕ) : 2 * s3_θ (s + 1) = s3_θ s := by
  simp only [s3_θ, pow_succ]
  ring

private theorem s3_rotOnWire_two_add_neg {N : ℕ} (s : ℕ) (q : Fin N) :
    t2_rotOnWire (s3_θ s) q * t2_rotOnWire (-s3_θ (s + 1)) q = t2_rotOnWire (s3_θ (s + 1)) q := by
  rw [← t2_rotOnWire_add, ← s3_two_mul_θ_succ s]
  congr 1; ring

private theorem s3_gateT_embedOp_eq_rotOnWire {N : ℕ} (q : Fin N) :
    embedOp (app1 gateT t2_gateT_mem q).gate.mat (app1 gateT t2_gateT_mem q).wires =
      t2_rotOnWire (s3_θ 2) q := by
  dsimp only [t2_rotOnWire, s3_θ, app1]
  rw [t2_rot_pi_div_4]

private theorem s3_gateT2_unitary_eq_rotOnWire {N : ℕ} (q : Fin N) :
    Circuit.unitary [app1 gateT t2_gateT_mem q, app1 gateT t2_gateT_mem q] =
      t2_rotOnWire (s3_θ 1) q := by
  rw [t2_unitary_cons, t2_unitary_cons, t2_unitary_nil, one_mul,
    s3_gateT_embedOp_eq_rotOnWire, ← t2_rotOnWire_add]
  congr 1
  simp only [s3_θ]; ring

private abbrev s3_Bank (d : ℕ) : Type := Fin d → Bool

private noncomputable def s3_bankVec (d : ℕ) (bank : s3_Bank d) (v : Fin d) : Bool → ℂ :=
  if bank v then resourceVec (s3_θ v.1) else plusVec

private theorem s3_norm_sq_bankVec (d : ℕ) (bank : s3_Bank d) (v : Fin d) :
    ‖s3_bankVec d bank v false‖ ^ 2 + ‖s3_bankVec d bank v true‖ ^ 2 = 1 := by
  dsimp only [s3_bankVec]
  split_ifs
  · exact t2_norm_sq_resourceVec _
  · exact t2_norm_sq_plusVec

private def s3_emptyCount {d : ℕ} (bank : s3_Bank d) : ℕ :=
  (Finset.univ.filter fun u : Fin d => !bank u).card

private def s3_pot {d : ℕ} (f : ℕ) (bank : s3_Bank d) : ℕ :=
  2 * f + s3_emptyCount bank

private theorem s3_emptyCount_update_false {d : ℕ} (bank : s3_Bank d)
    (u : Fin d) (hu : bank u = true) :
    s3_emptyCount (Function.update bank u false) = s3_emptyCount bank + 1 := by
  dsimp only [s3_emptyCount]
  have hset : Finset.univ.filter (fun v : Fin d => !Function.update bank u false v) =
      insert u (Finset.univ.filter fun v : Fin d => !bank v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hv : v = u
    · subst hv; simp [hu]
    · simp [hv]
  have hnot : u ∉ Finset.univ.filter (fun v : Fin d => !bank v) := by simp [hu]
  rw [hset, Finset.card_insert_of_notMem hnot]

private theorem s3_emptyCount_update_true {d : ℕ} (bank : s3_Bank d)
    (u : Fin d) (hu : bank u = false) :
    s3_emptyCount (Function.update bank u true) + 1 = s3_emptyCount bank := by
  dsimp only [s3_emptyCount]
  have hset : Finset.univ.filter (fun v : Fin d => !bank v) =
      insert u (Finset.univ.filter fun v : Fin d => !Function.update bank u true v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hv : v = u
    · subst hv; simp [hu]
    · simp [hv]
  have hnot : u ∉ Finset.univ.filter (fun v : Fin d => !Function.update bank u true v) := by simp
  rw [hset, Finset.card_insert_of_notMem hnot]

private def s3_ValidTarget (n d a_comp s : ℕ) (target : Fin (s3_N n d a_comp)) : Prop :=
  target.1 < n ∨ n + 2 * (d + a_comp) + s < target.1

private theorem s3_ValidTarget_dataWire (n d a_comp s : ℕ) (q : Fin n) :
    s3_ValidTarget n d a_comp s (s3_dataWire n d a_comp q) :=
  Or.inl q.2

private theorem s3_ValidTarget_pred {n d a_comp s' : ℕ} {target : Fin (s3_N n d a_comp)}
    (h : s3_ValidTarget n d a_comp (s' + 1) target) :
    s3_ValidTarget n d a_comp s' target := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

private theorem s3_ValidTarget_scratch (n d a_comp s' : ℕ) (hs : s' + 1 < d) :
    s3_ValidTarget n d a_comp s' (s3_scratchWire n d a_comp ⟨s' + 1, hs⟩) := by
  right
  simp only [s3_scratchWire, Fin.val_natAdd, s3_scratchEmb_val]
  omega

private theorem s3_targ_ne_spare (n d a_comp s : ℕ) (target : Fin (s3_N n d a_comp))
    (u : Fin d) (ht : s3_ValidTarget n d a_comp s target) :
    target ≠ s3_spareWire n d a_comp u := by
  intro heq
  have hu := u.2
  have hval := congrArg Fin.val heq
  simp only [s3_spareWire, Fin.val_natAdd, s3_copy2Emb_val, Fin.val_castAdd] at hval
  rcases ht with ht | ht <;> omega

private theorem s3_targ_ne_cat (n d a_comp s : ℕ) (target : Fin (s3_N n d a_comp))
    (u : Fin d) (ht : s3_ValidTarget n d a_comp s target) :
    target ≠ s3_catWire n d a_comp u := by
  intro heq
  have hu := u.2
  have hval := congrArg Fin.val heq
  simp only [s3_catWire, Fin.val_natAdd, s3_copy1Emb_val, Fin.val_castAdd] at hval
  rcases ht with ht | ht <;> omega

private theorem s3_targ_ne_scratch (n d a_comp s : ℕ) (target : Fin (s3_N n d a_comp))
    (t : Fin d) (hts : t.1 ≤ s) (ht : s3_ValidTarget n d a_comp s target) :
    target ≠ s3_scratchWire n d a_comp t := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [s3_scratchWire, Fin.val_natAdd, s3_scratchEmb_val] at hval
  rcases ht with ht | ht <;> omega

private def s3_w1 {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩

private def s3_w4 (n d a_comp : ℕ) (s : ℕ) (hs : s < d)
    (target : Fin (s3_N n d a_comp)) (htarg : s3_ValidTarget n d a_comp s target) :
    Fin 4 ↪ Fin (s3_N n d a_comp) :=
  let u : Fin d := ⟨s, hs⟩
  ⟨![s3_catWire n d a_comp u, target, s3_spareWire n d a_comp u, s3_scratchWire n d a_comp u], by
    intro i j hij
    have h01 : s3_catWire n d a_comp u ≠ target := (s3_targ_ne_cat n d a_comp s target u htarg).symm
    have h02 : s3_catWire n d a_comp u ≠ s3_spareWire n d a_comp u :=
      s3_catWire_ne_spareWire n d a_comp u u
    have h03 : s3_catWire n d a_comp u ≠ s3_scratchWire n d a_comp u :=
      s3_catWire_ne_scratchWire n d a_comp u u
    have h12 : target ≠ s3_spareWire n d a_comp u := s3_targ_ne_spare n d a_comp s target u htarg
    have h13 : target ≠ s3_scratchWire n d a_comp u :=
      s3_targ_ne_scratch n d a_comp s target u le_rfl htarg
    have h23 : s3_spareWire n d a_comp u ≠ s3_scratchWire n d a_comp u :=
      s3_spareWire_ne_scratchWire n d a_comp u u
    fin_cases i <;> fin_cases j <;> (try rfl)
    · exact False.elim (h01 hij)
    · exact False.elim (h02 hij)
    · exact False.elim (h03 hij)
    · exact False.elim (h01 hij.symm)
    · exact False.elim (h12 hij)
    · exact False.elim (h13 hij)
    · exact False.elim (h02 hij.symm)
    · exact False.elim (h12 hij.symm)
    · exact False.elim (h23 hij)
    · exact False.elim (h03 hij.symm)
    · exact False.elim (h13 hij.symm)
    · exact False.elim (h23 hij.symm)⟩

private def s3_HasAncStateLe (n d a_comp s_bound : ℕ) (bank : s3_Bank d) {m_ref : ℕ}
    (σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ) : Prop :=
  (∀ v : Fin d, v.1 ≤ s_bound →
    t2_HasPureWire (s3_catWire n d a_comp v) (resourceVec (s3_θ v.1)) σ) ∧
  (∀ v : Fin d, v.1 ≤ s_bound →
    t2_HasPureWire (s3_spareWire n d a_comp v) (s3_bankVec d bank v) σ) ∧
  (∀ t : Fin d, t.1 ≤ s_bound →
    t2_HasPureWire (s3_scratchWire n d a_comp t) (basisVec false) σ)

private theorem s3_HasAncStateLe_mono {n d a_comp s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    {bank : s3_Bank d} {m_ref : ℕ}
    {σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ}
    (h : s3_HasAncStateLe n d a_comp s₂ bank σ) :
    s3_HasAncStateLe n d a_comp s₁ bank σ :=
  ⟨fun v hv => h.1 v (le_trans hv hs),
   fun v hv => h.2.1 v (le_trans hv hs),
   fun t ht => h.2.2 t (le_trans ht hs)⟩

private theorem s3_hasPureWire_gradBankVec_cat {n d a_comp m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (v : Fin d) :
    t2_HasPureWire (s3_catWire n d a_comp v) (resourceVec (s3_θ v.1))
      (t2_tensorAncVec (s3_gradBankVec d a_comp) ρ) := by
  let idx := s3_copy1Emb d a_comp (Fin.castAdd a_comp v)
  let rest : Qubits ((d + a_comp) + ((d + a_comp) + d)) → ℂ := fun z =>
    ((∏ j ∈ Finset.univ.erase v, resourceVec (s3_θ j.1) (z (s3_copy1Emb d a_comp (Fin.castAdd a_comp j)))) *
      (∏ k : Fin a_comp, basisVec false (z (s3_copy1Emb d a_comp (Fin.natAdd d k))))) *
    (padZero a_comp (gradState d)).ofLp (z ∘ s3_copy2Emb d a_comp) *
    t2_ket0Anc d (z ∘ s3_scratchEmb d a_comp)
  refine t2_hasPureWire_tensorAncVec_of_factor idx (resourceVec (s3_θ v.1))
    (t2_norm_sq_resourceVec _) (s3_gradBankVec d a_comp) rest ?_ ?_ ρ
  · intro z
    dsimp only [s3_gradBankVec, rest, idx, s3_θ]
    rw [s3_padZero_eq_prod]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin d => resourceVec (Real.pi / 2 ^ j.1) ((z ∘ s3_copy1Emb d a_comp) (Fin.castAdd a_comp j)))
      (Finset.mem_univ v)]
    simp only [Function.comp_apply]
    ring
  · intro b z
    dsimp only [rest]
    have hcopy2 : t2_setWire idx b z ∘ s3_copy2Emb d a_comp = z ∘ s3_copy2Emb d a_comp := by
      funext i
      apply t2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, s3_copy1Emb_val, s3_copy2Emb_val, Fin.val_castAdd] at hv
      have hvlt := v.2; omega
    have hscr : t2_setWire idx b z ∘ s3_scratchEmb d a_comp = z ∘ s3_scratchEmb d a_comp := by
      funext t
      apply t2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, s3_copy1Emb_val, s3_scratchEmb_val, Fin.val_castAdd] at hv
      have hvlt := v.2; omega
    rw [hcopy2, hscr]
    congr 2
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : s3_copy1Emb d a_comp (Fin.castAdd a_comp j) ≠ idx := by
        intro heq
        apply (Finset.mem_erase.1 hj).1
        exact Fin.castAdd_injective d a_comp ((s3_copy1Emb d a_comp).injective heq)
      rw [t2_setWire_of_ne hne]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hne : s3_copy1Emb d a_comp (Fin.natAdd d k) ≠ idx := by
        intro heq
        have hv := congrArg Fin.val ((s3_copy1Emb d a_comp).injective heq)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have hvlt := v.2; omega
      rw [t2_setWire_of_ne hne]

private theorem s3_hasPureWire_gradBankVec_spare {n d a_comp m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (v : Fin d) :
    t2_HasPureWire (s3_spareWire n d a_comp v) (resourceVec (s3_θ v.1))
      (t2_tensorAncVec (s3_gradBankVec d a_comp) ρ) := by
  let idx := s3_copy2Emb d a_comp (Fin.castAdd a_comp v)
  let rest : Qubits ((d + a_comp) + ((d + a_comp) + d)) → ℂ := fun z =>
    (padZero a_comp (gradState d)).ofLp (z ∘ s3_copy1Emb d a_comp) *
    ((∏ j ∈ Finset.univ.erase v, resourceVec (s3_θ j.1) (z (s3_copy2Emb d a_comp (Fin.castAdd a_comp j)))) *
      (∏ k : Fin a_comp, basisVec false (z (s3_copy2Emb d a_comp (Fin.natAdd d k))))) *
    t2_ket0Anc d (z ∘ s3_scratchEmb d a_comp)
  refine t2_hasPureWire_tensorAncVec_of_factor idx (resourceVec (s3_θ v.1))
    (t2_norm_sq_resourceVec _) (s3_gradBankVec d a_comp) rest ?_ ?_ ρ
  · intro z
    dsimp only [s3_gradBankVec, rest, idx, s3_θ]
    rw [s3_padZero_eq_prod a_comp (z ∘ s3_copy2Emb d a_comp)]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j : Fin d => resourceVec (Real.pi / 2 ^ j.1) ((z ∘ s3_copy2Emb d a_comp) (Fin.castAdd a_comp j)))
      (Finset.mem_univ v)]
    simp only [Function.comp_apply]
    ring
  · intro b z
    dsimp only [rest]
    have hcopy1 : t2_setWire idx b z ∘ s3_copy1Emb d a_comp = z ∘ s3_copy1Emb d a_comp := by
      funext i
      apply t2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, s3_copy1Emb_val, s3_copy2Emb_val, Fin.val_castAdd] at hv
      have hilt := i.2; omega
    have hscr : t2_setWire idx b z ∘ s3_scratchEmb d a_comp = z ∘ s3_scratchEmb d a_comp := by
      funext t
      apply t2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, s3_copy2Emb_val, s3_scratchEmb_val, Fin.val_castAdd] at hv
      have hvlt := v.2; omega
    rw [hcopy1, hscr]
    congr 1
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      have hne : s3_copy2Emb d a_comp (Fin.castAdd a_comp j) ≠ idx := by
        intro heq
        apply (Finset.mem_erase.1 hj).1
        exact Fin.castAdd_injective d a_comp ((s3_copy2Emb d a_comp).injective heq)
      rw [t2_setWire_of_ne hne]
    · refine Finset.prod_congr rfl fun k _ => ?_
      have hne : s3_copy2Emb d a_comp (Fin.natAdd d k) ≠ idx := by
        intro heq
        have hv := congrArg Fin.val ((s3_copy2Emb d a_comp).injective heq)
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
        have hvlt := v.2; omega
      rw [t2_setWire_of_ne hne]

private theorem s3_hasPureWire_gradBankVec_scratch {n d a_comp m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (t : Fin d) :
    t2_HasPureWire (s3_scratchWire n d a_comp t) (basisVec false)
      (t2_tensorAncVec (s3_gradBankVec d a_comp) ρ) := by
  let idx := s3_scratchEmb d a_comp t
  let rest : Qubits ((d + a_comp) + ((d + a_comp) + d)) → ℂ := fun z =>
    (padZero a_comp (gradState d)).ofLp (z ∘ s3_copy1Emb d a_comp) *
    (padZero a_comp (gradState d)).ofLp (z ∘ s3_copy2Emb d a_comp) *
    (∏ t' ∈ Finset.univ.erase t, basisVec false (z (s3_scratchEmb d a_comp t')))
  refine t2_hasPureWire_tensorAncVec_of_factor idx (basisVec false)
    (t2_norm_sq_basisVec false) (s3_gradBankVec d a_comp) rest ?_ ?_ ρ
  · intro z
    dsimp only [s3_gradBankVec, rest, idx]
    have hket : t2_ket0Anc d (z ∘ s3_scratchEmb d a_comp) =
        ∏ t' : Fin d, basisVec false (z (s3_scratchEmb d a_comp t')) := by
      simp only [t2_ket0Anc]
      by_cases h : z ∘ s3_scratchEmb d a_comp = fun _ => false
      · rw [if_pos h]
        symm
        exact Finset.prod_eq_one fun t' _ => by
          have ht' : z (s3_scratchEmb d a_comp t') = false := congrFun h t'
          simp only [basisVec, ht', ↓reduceIte]
      · rw [if_neg h]
        have hnot : ∃ t' : Fin d, z (s3_scratchEmb d a_comp t') ≠ false := by
          by_contra hall; push Not at hall; exact h (funext hall)
        rcases hnot with ⟨t', ht'⟩
        symm; exact Finset.prod_eq_zero (Finset.mem_univ t') (by rw [basisVec, if_neg ht'])
    rw [hket, ← Finset.mul_prod_erase Finset.univ
      (fun t' : Fin d => basisVec false (z (s3_scratchEmb d a_comp t')))
      (Finset.mem_univ t)]
    ring
  · intro b z
    dsimp only [rest]
    have hcopy1 : t2_setWire idx b z ∘ s3_copy1Emb d a_comp = z ∘ s3_copy1Emb d a_comp := by
      funext i
      apply t2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, s3_copy1Emb_val, s3_scratchEmb_val] at hv
      have hilt := i.2; omega
    have hcopy2 : t2_setWire idx b z ∘ s3_copy2Emb d a_comp = z ∘ s3_copy2Emb d a_comp := by
      funext i
      apply t2_setWire_of_ne
      intro heq
      have hv := congrArg Fin.val heq
      simp only [idx, s3_copy2Emb_val, s3_scratchEmb_val] at hv
      have hilt := i.2; omega
    rw [hcopy1, hcopy2]
    congr 1
    refine Finset.prod_congr rfl fun t' ht' => ?_
    have hne : s3_scratchEmb d a_comp t' ≠ idx := by
      intro heq
      apply (Finset.mem_erase.1 ht').1
      exact (s3_scratchEmb d a_comp).injective heq
    rw [t2_setWire_of_ne hne]

private theorem s3_HasAncStateLe_init (n d a_comp : ℕ) {m_ref : ℕ}
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    s3_HasAncStateLe n d a_comp (d - 1) (fun _ => true)
      (t2_tensorAncVec (s3_gradBankVec d a_comp) ρ) := by
  refine ⟨fun v _ => s3_hasPureWire_gradBankVec_cat ρ v, fun v _ => ?_,
    fun t _ => s3_hasPureWire_gradBankVec_scratch ρ t⟩
  dsimp only [s3_bankVec]
  rw [if_pos rfl]
  exact s3_hasPureWire_gradBankVec_spare ρ v

private theorem s3_HasAncStateLe_unitConj_embedOp
    {k n d a_comp s_bound m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin (s3_N n d a_comp))
    (hw_cat : ∀ v : Fin d, v.1 ≤ s_bound → s3_catWire n d a_comp v ∉ Set.range w)
    (hw_spare : ∀ v : Fin d, v.1 ≤ s_bound → s3_spareWire n d a_comp v ∉ Set.range w)
    (hw_scr : ∀ t : Fin d, t.1 ≤ s_bound → s3_scratchWire n d a_comp t ∉ Set.range w)
    {bank : s3_Bank d}
    {σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ}
    (h : s3_HasAncStateLe n d a_comp s_bound bank σ) :
    s3_HasAncStateLe n d a_comp s_bound bank (t2_unitConj (embedOp M w) σ) := by
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun t ht => ?_⟩
  · dsimp only [t2_HasPureWire]
    rw [← t2_traceAndSetWire_unitConj_embedOp M w (hw_cat v hv), h.1 v hv]
  · dsimp only [t2_HasPureWire]
    rw [← t2_traceAndSetWire_unitConj_embedOp M w (hw_spare v hv), h.2.1 v hv]
  · dsimp only [t2_HasPureWire]
    rw [← t2_traceAndSetWire_unitConj_embedOp M w (hw_scr t ht), h.2.2 t ht]

private theorem s3_HasAncStateLe_unitConj_data
    {k n d a_comp s_bound m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    {bank : s3_Bank d}
    {σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ}
    (h : s3_HasAncStateLe n d a_comp s_bound bank σ) :
    s3_HasAncStateLe n d a_comp s_bound bank
      (t2_unitConj (embedOp M (w.trans (s3_dataWireEmb n d a_comp))) σ) := by
  refine s3_HasAncStateLe_unitConj_embedOp M (w.trans (s3_dataWireEmb n d a_comp))
    (fun v _ => by rintro ⟨i, hi⟩; exact s3_dataWire_ne_catWire n d a_comp (w i) v hi)
    (fun v _ => by rintro ⟨i, hi⟩; exact s3_dataWire_ne_spareWire n d a_comp (w i) v hi)
    (fun t _ => by rintro ⟨i, hi⟩; exact s3_dataWire_ne_scratchWire n d a_comp (w i) t hi) h

private theorem s3_t2_traceAndSetWire_smul {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (c : ℂ) (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_traceAndSetWire q v (c • σ) = c • t2_traceAndSetWire q v σ := by
  ext p₁ p₂
  simp only [t2_traceAndSetWire, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

private theorem s3_HasAncStateLe_of_proj_smul
    {n d a_comp s_bound m_ref : ℕ} (q : Fin n) (out : Bool) {p : ℝ} (hp : p ≠ 0)
    {bank : s3_Bank d}
    {σ σ_out : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ}
    (h : s3_HasAncStateLe n d a_comp s_bound bank σ)
    (heq : t2_unitConj (AdaptiveCircuit.proj (s3_dataWire n d a_comp q) out) σ = (p : ℂ) • σ_out) :
    s3_HasAncStateLe n d a_comp s_bound bank σ_out := by
  have hpc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
  have hcancel : ∀ q_anc : Fin (s3_N n d a_comp), q_anc ≠ s3_dataWire n d a_comp q →
      ∀ v : Bool → ℂ, t2_HasPureWire q_anc v σ → t2_HasPureWire q_anc v σ_out := by
    intro q_anc hne v hpure
    have h1 : (p : ℂ) • t2_traceAndSetWire q_anc v σ_out = (p : ℂ) • σ_out := by
      rw [← s3_t2_traceAndSetWire_smul, ← heq,
        ← t2_traceAndSetWire_unitConj_proj hne out v σ, hpure, heq]
    exact smul_right_injective _ hpc h1
  exact ⟨fun v hv => hcancel _ (s3_dataWire_ne_catWire n d a_comp q v).symm _ (h.1 v hv),
    fun v hv => hcancel _ (s3_dataWire_ne_spareWire n d a_comp q v).symm _ (h.2.1 v hv),
    fun t ht => hcancel _ (s3_dataWire_ne_scratchWire n d a_comp q t).symm _ (h.2.2 t ht)⟩

private theorem s3_qubits_add_sum {n a : ℕ} (f : Qubits (n + a) → ℂ) :
    (∑ x : Qubits (n + a), f x) = ∑ x : Qubits n, ∑ j : Qubits a, f (Fin.append x j) := by
  rw [← Fintype.sum_equiv (t2_appendEquiv n a) (fun p => f (Fin.append p.1 p.2)) f (fun _ => rfl)]
  exact Fintype.sum_prod_type _

private theorem s3_partialTraceAnc_unitConj_data {n a m_ref : ℕ}
    (K : Matrix (Qubits n) (Qubits n) ℂ)
    (K_big : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ)
    (hK : ∀ (y₁ y₂ : Qubits n) (z₁ z₂ : Qubits a),
      K_big (Fin.append y₁ z₁) (Fin.append y₂ z₂) = if z₁ = z₂ then K y₁ y₂ else 0)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc (t2_unitConj K_big σ) = t2_unitConj K (t2_partialTraceAnc σ) := by
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  simp only [t2_partialTraceAnc, t2_unitConj, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hL : ∀ j : Qubits a,
      (∑ i₃ : Fin m_ref, ∑ u₁ : Qubits (n + a),
        (∑ i₄ : Fin m_ref, ∑ u₂ : Qubits (n + a),
          ((if i₁ = i₄ then (1 : ℂ) else 0) * K_big (Fin.append y₁ j) u₂) *
            σ (i₄, u₂) (i₃, u₁)) *
          star ((if i₂ = i₃ then (1 : ℂ) else 0) * K_big (Fin.append y₂ j) u₁)) =
      ∑ x₁ : Qubits n, ∑ x₂ : Qubits n,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
    intro j
    rw [Finset.sum_eq_single i₂
      (fun i₃ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
    have hi4 : ∀ u₁ : Qubits (n + a),
        (∑ i₄ : Fin m_ref, ∑ u₂ : Qubits (n + a),
          ((if i₁ = i₄ then (1 : ℂ) else 0) * K_big (Fin.append y₁ j) u₂) *
            σ (i₄, u₂) (i₂, u₁)) =
        ∑ u₂ : Qubits (n + a), K_big (Fin.append y₁ j) u₂ * σ (i₁, u₂) (i₂, u₁) := by
      intro u₁
      rw [Finset.sum_eq_single i₁
        (fun i₄ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
      simp only [↓reduceIte, one_mul]
    rw [Finset.sum_congr rfl fun u₁ _ => by rw [hi4 u₁]]
    rw [s3_qubits_add_sum (n := n) (a := a)]
    have hinner : ∀ x₂ : Qubits n, ∀ z₂ : Qubits a,
        (∑ u₂ : Qubits (n + a),
          K_big (Fin.append y₁ j) u₂ * σ (i₁, u₂) (i₂, Fin.append x₂ z₂)) *
          star (K_big (Fin.append y₂ j) (Fin.append x₂ z₂)) =
        if z₂ = j then
          (∑ x₁ : Qubits n, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂)
        else 0 := by
      intro x₂ z₂
      rw [hK y₂ x₂ j z₂]
      by_cases hzj : z₂ = j
      · subst hzj
        simp only [↓reduceIte]
        congr 1
        rw [s3_qubits_add_sum (n := n) (a := a)]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        have h3 : ∀ z₁ : Qubits a,
            K_big (Fin.append y₁ z₂) (Fin.append x₁ z₁) *
              σ (i₁, Fin.append x₁ z₁) (i₂, Fin.append x₂ z₂) =
            if z₂ = z₁ then K y₁ x₁ * σ (i₁, Fin.append x₁ z₂) (i₂, Fin.append x₂ z₂) else 0 := by
          intro z₁
          rw [hK y₁ x₁ z₂ z₁]
          split_ifs with hzz
          · subst hzz; rfl
          · simp
        rw [Finset.sum_congr rfl fun z₁ _ => h3 z₁, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
      · have hne : j ≠ z₂ := Ne.symm hzj
        simp [hzj, hne]
    simp_rw [hinner]
    have h4 : ∀ x₂ : Qubits n,
        (∑ z₂ : Qubits a,
          if z₂ = j then
            (∑ x₁ : Qubits n, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
              star (K y₂ x₂)
          else 0) =
        (∑ x₁ : Qubits n, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
          star (K y₂ x₂) := by
      intro x₂
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [h4, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun j _ => hL j]
  rw [Finset.sum_eq_single i₂
    (fun i₃ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
  simp only [↓reduceIte, one_mul]
  have hi4R : ∀ x₂ : Qubits n,
      (∑ i₄ : Fin m_ref, ∑ x₁ : Qubits n,
        ((if i₁ = i₄ then (1 : ℂ) else 0) * K y₁ x₁) *
          ∑ j : Qubits a, σ (i₄, Fin.append x₁ j) (i₂, Fin.append x₂ j)) =
      ∑ x₁ : Qubits n,
        K y₁ x₁ * ∑ j : Qubits a, σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) := by
    intro x₂
    rw [Finset.sum_eq_single i₁
      (fun i₄ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
  have hLHS :
      (∑ j : Qubits a, ∑ x₁ : Qubits n, ∑ x₂ : Qubits n,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂)) =
      ∑ x₁ : Qubits n, ∑ x₂ : Qubits n, ∑ j : Qubits a,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
  have hRHS :
      (∑ x₂ : Qubits n,
        (∑ i₄ : Fin m_ref, ∑ x₁ : Qubits n,
          ((if i₁ = i₄ then (1 : ℂ) else 0) * K y₁ x₁) *
            ∑ j : Qubits a, σ (i₄, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
          star (K y₂ x₂)) =
      ∑ x₁ : Qubits n, ∑ x₂ : Qubits n, ∑ j : Qubits a,
        K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
    have hR1 :
        (∑ x₂ : Qubits n,
          (∑ i₄ : Fin m_ref, ∑ x₁ : Qubits n,
            ((if i₁ = i₄ then (1 : ℂ) else 0) * K y₁ x₁) *
              ∑ j : Qubits a, σ (i₄, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂)) =
        ∑ x₂ : Qubits n,
          (∑ x₁ : Qubits n,
            ∑ j : Qubits a, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂) := by
      refine Finset.sum_congr rfl fun x₂ _ => congrArg (· * star (K y₂ x₂)) ?_
      rw [hi4R x₂]
      exact Finset.sum_congr rfl fun x₁ _ => Finset.mul_sum _ _ _
    rw [hR1]
    have hR2 :
        (∑ x₂ : Qubits n,
          (∑ x₁ : Qubits n,
            ∑ j : Qubits a, K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j)) *
            star (K y₂ x₂)) =
        ∑ x₂ : Qubits n, ∑ x₁ : Qubits n, ∑ j : Qubits a,
          K y₁ x₁ * σ (i₁, Fin.append x₁ j) (i₂, Fin.append x₂ j) * star (K y₂ x₂) := by
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_mul _ _ _
    rw [hR2]
    exact Finset.sum_comm
  exact hLHS.trans hRHS.symm

private theorem s3_partialTraceAnc_unitConj_embedOp_data {k n a m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc
        (t2_unitConj (embedOp M (w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩)) σ) =
      t2_unitConj (embedOp M w) (t2_partialTraceAnc σ) := by
  refine s3_partialTraceAnc_unitConj_data (embedOp M w) _ ?_ σ
  intro y₁ y₂ z₁ z₂
  let w_big : Fin k ↪ Fin (n + a) := w.trans ⟨Fin.castAdd a, Fin.castAdd_injective n a⟩
  change (if ∀ q : Fin (n + a), q ∉ Set.range w_big → Fin.append y₁ z₁ q = Fin.append y₂ z₂ q
      then M (Fin.append y₁ z₁ ∘ w_big) (Fin.append y₂ z₂ ∘ w_big) else 0) =
    if z₁ = z₂ then
      (if ∀ i : Fin n, i ∉ Set.range w → y₁ i = y₂ i then M (y₁ ∘ w) (y₂ ∘ w) else 0)
    else 0
  have hcomp : ∀ (y : Qubits n) (z : Qubits a), Fin.append y z ∘ w_big = y ∘ w := by
    intro y z; funext c; exact Fin.append_left y z (w c)
  rw [hcomp y₁ z₁, hcomp y₂ z₂]
  have hcond :
      (∀ q : Fin (n + a), q ∉ Set.range w_big → Fin.append y₁ z₁ q = Fin.append y₂ z₂ q) ↔
      (z₁ = z₂ ∧ ∀ i : Fin n, i ∉ Set.range w → y₁ i = y₂ i) := by
    constructor
    · intro h
      refine ⟨funext fun j => ?_, fun i hi => ?_⟩
      · have hj : Fin.natAdd n j ∉ Set.range w_big := by
          rintro ⟨c, hc⟩
          have hc' := congrArg Fin.val hc
          change (Fin.castAdd a (w c)).1 = (Fin.natAdd n j).1 at hc'
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hc'
          omega
        simpa [Fin.append_right] using h (Fin.natAdd n j) hj
      · have hi' : Fin.castAdd a i ∉ Set.range w_big := by
          rintro ⟨c, hc⟩; exact hi ⟨c, Fin.castAdd_injective n a hc⟩
        simpa [Fin.append_left] using h (Fin.castAdd a i) hi'
    · rintro ⟨hz, hy⟩ q
      refine Fin.addCases (fun i hq => ?_) (fun j _ => ?_) q
      · rw [Fin.append_left, Fin.append_left]
        apply hy i; rintro ⟨c, rfl⟩; exact hq ⟨c, rfl⟩
      · rw [Fin.append_right, Fin.append_right, hz]
  by_cases h1 : ∀ q : Fin (n + a), q ∉ Set.range w_big → Fin.append y₁ z₁ q = Fin.append y₂ z₂ q
  · have h2 := hcond.mp h1
    rw [if_pos h1, if_pos h2.1, if_pos h2.2]
  · rw [if_neg h1]
    by_cases hz : z₁ = z₂
    · rw [if_pos hz]
      have hnot : ¬ ∀ i : Fin n, i ∉ Set.range w → y₁ i = y₂ i := fun hy => h1 (hcond.mpr ⟨hz, hy⟩)
      rw [if_neg hnot]
    · rw [if_neg hz]

private theorem s3_partialTraceAnc_unitConj_proj_data {n a m_ref : ℕ}
    (q : Fin n) (b : Bool)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc (t2_unitConj (AdaptiveCircuit.proj (Fin.castAdd a q) b) σ) =
      t2_unitConj (AdaptiveCircuit.proj q b) (t2_partialTraceAnc σ) := by
  refine s3_partialTraceAnc_unitConj_data (AdaptiveCircuit.proj q b) _ ?_ σ
  intro y₁ y₂ z₁ z₂
  simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Fin.append_left]
  by_cases hy : y₁ = y₂ <;> by_cases hz : z₁ = z₂
  · subst hy; subst hz; simp
  · have hne : Fin.append y₁ z₁ ≠ Fin.append y₂ z₂ := by
      intro h; apply hz; funext j
      have := congrFun h (Fin.natAdd n j); simpa [Fin.append_right] using this
    simp [hz, hne]
  · have hne : Fin.append y₁ z₁ ≠ Fin.append y₂ z₂ := by
      intro h; apply hy; funext i
      have := congrFun h (Fin.castAdd a i); simpa [Fin.append_left] using this
    simp [hy, hne]
  · have hne : Fin.append y₁ z₁ ≠ Fin.append y₂ z₂ := by
      intro h; apply hz; funext j
      have := congrFun h (Fin.natAdd n j); simpa [Fin.append_right] using this
    simp [hz, hne]

private theorem s3_channelRef_prependCircuit {S : Set Gate} {n : ℕ}
    (c : Circuit S n) (B : AdaptiveCircuit S n) (m : ℕ)
    (σ : Matrix (Fin m × Qubits n) (Fin m × Qubits n) ℂ) :
    (t2_prependCircuit c B).channelRef m σ = B.channelRef m (t2_unitConj c.unitary σ) := by
  induction c generalizing σ with
  | nil => rw [t2_prependCircuit, List.foldr_nil, t2_unitary_nil, t2_unitConj_one]
  | cons g gs ih =>
      dsimp only [t2_prependCircuit]
      rw [List.foldr_cons]
      change (AdaptiveCircuit.gate g (t2_prependCircuit gs B)).channelRef m σ = _
      rw [t2_channelRef_gate, ih, t2_unitary_cons, t2_unitConj_mul]

private theorem s3_partialTraceAnc_tensorAncVec {n a m_ref : ℕ}
    {χ : Qubits a → ℂ} (hχ : (∑ z : Qubits a, ‖χ z‖ ^ 2) = 1)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    t2_partialTraceAnc (t2_tensorAncVec χ ρ) = ρ := by
  have hsum : (∑ z : Qubits a, χ z * star (χ z)) = 1 := by
    have hmul : ∀ z : Qubits a, χ z * star (χ z) = ((‖χ z‖ ^ 2 : ℝ) : ℂ) := by
      intro z; rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    simp_rw [hmul, ← Complex.ofReal_sum, hχ, Complex.ofReal_one]
  ext ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
  simp only [t2_partialTraceAnc, t2_tensorAncVec, Matrix.of_apply]
  have heq : ∀ j : Qubits a,
      ρ (i₁, fun i => Fin.append y₁ j (Fin.castAdd a i))
        (i₂, fun i => Fin.append y₂ j (Fin.castAdd a i)) *
        χ (fun k => Fin.append y₁ j (Fin.natAdd n k)) *
        star (χ (fun k => Fin.append y₂ j (Fin.natAdd n k))) =
      ρ (i₁, y₁) (i₂, y₂) * (χ j * star (χ j)) := by
    intro j
    have hy1 : (fun i => Fin.append y₁ j (Fin.castAdd a i)) = y₁ := funext fun i => Fin.append_left y₁ j i
    have hy2 : (fun i => Fin.append y₂ j (Fin.castAdd a i)) = y₂ := funext fun i => Fin.append_left y₂ j i
    have hj1 : (fun k => Fin.append y₁ j (Fin.natAdd n k)) = j := funext fun k => Fin.append_right y₁ j k
    have hj2 : (fun k => Fin.append y₂ j (Fin.natAdd n k)) = j := funext fun k => Fin.append_right y₂ j k
    rw [hy1, hy2, hj1, hj2, mul_assoc]
  simp_rw [heq, ← Finset.mul_sum, hsum, mul_one]

private theorem s3_t2_traceAndSetWire_comm {N m_ref : ℕ} {q₁ q₂ : Fin N} (hne : q₁ ≠ q₂)
    (v₁ v₂ : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_traceAndSetWire q₁ v₁ (t2_traceAndSetWire q₂ v₂ σ) =
      t2_traceAndSetWire q₂ v₂ (t2_traceAndSetWire q₁ v₁ σ) := by
  have hupd : ∀ (x : Qubits N) (b₁ b₂ : Bool),
      Function.update (Function.update x q₁ b₁) q₂ b₂ =
        Function.update (Function.update x q₂ b₂) q₁ b₁ := by
    intro x b₁ b₂; funext a
    by_cases h1 : a = q₁ <;> by_cases h2 : a = q₂ <;> simp [h1, h2, hne, hne.symm]
  ext p₁ p₂
  simp only [t2_traceAndSetWire, Matrix.of_apply, t2_setWire,
    Function.update_of_ne hne.symm, Function.update_of_ne hne, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun b₁ _ => ?_
  rw [hupd p₁.2 b₁ b₂, hupd p₂.2 b₁ b₂]
  ring

private def s3_wireResetKraus {N : ℕ} (q : Fin N) (v : Bool → ℂ) (b : Bool) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.of fun y z => if z = t2_setWire q b y then v (y q) else 0

private theorem s3_wireResetKraus_action {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t2_unitConj (s3_wireResetKraus q v false) σ +
      t2_unitConj (s3_wireResetKraus q v true) σ =
    t2_traceAndSetWire q v σ := by
  have hterm : ∀ b : Bool, ∀ p₁ p₂ : Fin m_ref × Qubits N,
      t2_unitConj (s3_wireResetKraus q v b) σ p₁ p₂ =
        σ (p₁.1, t2_setWire q b p₁.2) (p₂.1, t2_setWire q b p₂.2) *
          v (p₁.2 q) * star (v (p₂.2 q)) := by
    intro b ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
    simp only [t2_unitConj, s3_wireResetKraus, Matrix.mul_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i₂
      (fun i₃ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (t2_setWire q b y₂)
      (fun u₁ _ hu => by simp [hu]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single i₁
      (fun i₄ _ hi => by simp [hi.symm]) (fun h => False.elim (h (Finset.mem_univ _)))]
    rw [Finset.sum_eq_single (t2_setWire q b y₁)
      (fun u₂ _ hu => by simp [hu]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte, one_mul]
    ring
  ext p₁ p₂
  simp only [Matrix.add_apply, t2_traceAndSetWire, Matrix.of_apply, Fintype.sum_bool,
    hterm false p₁ p₂, hterm true p₁ p₂]
  ring

private theorem s3_wireResetKraus_sum_one {N : ℕ} (q : Fin N) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1) :
    (s3_wireResetKraus q v false)ᴴ * s3_wireResetKraus q v false +
      (s3_wireResetKraus q v true)ᴴ * s3_wireResetKraus q v true = 1 := by
  have hnorm : star (v false) * v false + star (v true) * v true = 1 := by
    have hmul : ∀ b : Bool, star (v b) * v b = ((‖v b‖ ^ 2 : ℝ) : ℂ) := by
      intro b; rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul false, hmul true, ← Complex.ofReal_add, hv, Complex.ofReal_one]
  ext z₁ z₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    s3_wireResetKraus, Matrix.of_apply, Matrix.one_apply]
  by_cases hzz : z₁ = z₂
  · subst hzz
    simp only [↓reduceIte]
    have hsplit : ∀ b : Bool,
        (∑ y : Qubits N,
          star (if z₁ = t2_setWire q b y then v (y q) else 0) *
            (if z₁ = t2_setWire q b y then v (y q) else 0)) =
        if z₁ q = b then
          (∑ y : Qubits N,
            if y = t2_setWire q false z₁ ∨ y = t2_setWire q true z₁ then
              star (v (y q)) * v (y q) else 0)
        else 0 := by
      intro b
      by_cases hzb : z₁ q = b
      · rw [if_pos hzb]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hiff : z₁ = t2_setWire q b y ↔
            (y = t2_setWire q false z₁ ∨ y = t2_setWire q true z₁) := by
          constructor
          · intro h
            subst h
            cases hyq : y q
            · left; funext a; by_cases ha : a = q
              · subst ha; simp [t2_setWire, hyq]
              · simp [t2_setWire, Function.update_of_ne ha]
            · right; funext a; by_cases ha : a = q
              · subst ha; simp [t2_setWire, hyq]
              · simp [t2_setWire, Function.update_of_ne ha]
          · rintro (rfl | rfl)
            · funext a; by_cases ha : a = q
              · subst ha; simp [t2_setWire, hzb]
              · simp [t2_setWire, Function.update_of_ne ha]
            · funext a; by_cases ha : a = q
              · subst ha; simp [t2_setWire, hzb]
              · simp [t2_setWire, Function.update_of_ne ha]
        by_cases hy : z₁ = t2_setWire q b y
        · rw [if_pos hy, if_pos (hiff.mp hy)]
        · rw [if_neg hy, if_neg (mt hiff.mpr hy), star_zero, mul_zero]
      · rw [if_neg hzb]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : z₁ ≠ t2_setWire q b y := by
          intro h; apply hzb
          have := congrFun h q; simpa [t2_setWire] using this
        simp [hne]
    rw [hsplit false, hsplit true]
    have hdisj : t2_setWire q false z₁ ≠ t2_setWire q true z₁ := by
      intro h; have := congrFun h q; simp [t2_setWire] at this
    have hpair :
        (∑ y : Qubits N,
          if y = t2_setWire q false z₁ ∨ y = t2_setWire q true z₁ then
            star (v (y q)) * v (y q) else 0) = 1 := by
      have hsep : ∀ y : Qubits N,
          (if y = t2_setWire q false z₁ ∨ y = t2_setWire q true z₁ then
            star (v (y q)) * v (y q) else 0) =
          (if y = t2_setWire q false z₁ then star (v (y q)) * v (y q) else 0) +
          (if y = t2_setWire q true z₁ then star (v (y q)) * v (y q) else 0) := by
        intro y
        by_cases h1 : y = t2_setWire q false z₁
        · subst h1; simp [hdisj]
        · by_cases h2 : y = t2_setWire q true z₁
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hsep, Finset.sum_add_distrib]
      have hterm : ∀ b : Bool,
          (∑ y : Qubits N,
            if y = t2_setWire q b z₁ then star (v (y q)) * v (y q) else 0) =
          star (v b) * v b := by
        intro b
        rw [Finset.sum_eq_single (t2_setWire q b z₁)
          (fun y _ hy => if_neg hy) (fun h => False.elim (h (Finset.mem_univ _)))]
        simp [t2_setWire]
      rw [hterm false, hterm true]
      exact hnorm
    rw [hpair]
    cases z₁ q <;> simp
  · simp only [hzz, ↓reduceIte]
    have hzero : ∀ b : Bool,
        (∑ y : Qubits N,
          star (if z₁ = t2_setWire q b y then v (y q) else 0) *
            (if z₂ = t2_setWire q b y then v (y q) else 0)) = 0 := by
      intro b
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : z₁ = t2_setWire q b y
      · have h2 : z₂ ≠ t2_setWire q b y := fun h2 => hzz (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    rw [hzero false, hzero true, add_zero]

private theorem s3_t2_traceAndSetWire_isDensityOperator {N m_ref : ℕ}
    (q : Fin N) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : WildeQIT.IsDensityOperator σ) :
    WildeQIT.IsDensityOperator (t2_traceAndSetWire q v σ) := by
  rw [← s3_wireResetKraus_action q v σ]
  refine ⟨(hσ.1.mul_mul_conjTranspose_same _).add (hσ.1.mul_mul_conjTranspose_same _), ?_⟩
  have htr_conj : ∀ K : Matrix (Qubits N) (Qubits N) ℂ,
      (t2_unitConj K σ).trace =
        (σ * (((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K)ᴴ *
          ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ K))).trace := by
    intro K
    dsimp only [t2_unitConj]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  rw [Matrix.trace_add, htr_conj, htr_conj, ← Matrix.trace_add, ← Matrix.mul_add]
  have h1 :
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ s3_wireResetKraus q v false)ᴴ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ s3_wireResetKraus q v false) +
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ s3_wireResetKraus q v true)ᴴ *
        ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ s3_wireResetKraus q v true) = 1 := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul,
      ← Matrix.kronecker_add, s3_wireResetKraus_sum_one q v hv, Matrix.one_kronecker_one]
  rw [h1, Matrix.mul_one, hσ.2]

private theorem s3_partialTraceAnc_traceAndSetWire {n a m_ref : ℕ} (u : Fin a) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t2_partialTraceAnc (t2_traceAndSetWire (Fin.natAdd n u) v σ) = t2_partialTraceAnc σ := by
  ext p₁ p₂
  simp only [t2_partialTraceAnc, t2_traceAndSetWire, Matrix.of_apply]
  have happend_set : ∀ (p : Qubits n) (j : Qubits a) (b : Bool),
      t2_setWire (Fin.natAdd n u) b (Fin.append p j) = Fin.append p (t2_setWire u b j) := by
    intro p j b; funext k
    rcases lt_or_ge k.val n with hlt | hge
    · let i : Fin n := ⟨k.val, hlt⟩
      have hk : k = Fin.castAdd a i := Fin.ext rfl
      have hne : k ≠ Fin.natAdd n u := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [t2_setWire_of_ne hne, hk, Fin.append_left, Fin.append_left]
    · have hk : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := by ext; simp; omega
      rw [hk]
      by_cases hju : (⟨k.val - n, by omega⟩ : Fin a) = u
      · rw [hju, t2_setWire_self, Fin.append_right, t2_setWire_self]
      · have hne : Fin.natAdd n ⟨k.val - n, by omega⟩ ≠ Fin.natAdd n u :=
          fun h => hju (Fin.natAdd_injective a n h)
        rw [t2_setWire_of_ne hne, Fin.append_right, Fin.append_right, t2_setWire_of_ne hju]
  have happend_at : ∀ (p : Qubits n) (j : Qubits a),
      Fin.append p j (Fin.natAdd n u) = j u := fun p j => Fin.append_right p j u
  simp_rw [happend_set, happend_at]
  let G : Qubits a → ℂ := fun j => σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)
  change (∑ j : Qubits a, (∑ b : Bool, G (t2_setWire u b j)) * v (j u) * star (v (j u))) =
    ∑ j : Qubits a, G j
  have hsplit : ∀ b : Bool,
      (∑ j : Qubits a, G (t2_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
    intro b
    have hsplit_c : (∑ j : Qubits a, G (t2_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ c : Bool, (v c * star (v c)) *
          (∑ j : Qubits a, if j u = c then G (t2_setWire u b j) else 0) := by
      have h1 : ∀ j : Qubits a,
          G (t2_setWire u b j) * (v (j u) * star (v (j u))) =
            ∑ c : Bool, (v c * star (v c)) * (if j u = c then G (t2_setWire u b j) else 0) := by
        intro j; rw [Fintype.sum_bool]; cases hj : j u <;> simp [mul_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => by rw [Finset.mul_sum])
    rw [hsplit_c]
    have hconst : ∀ c : Bool,
        (∑ j : Qubits a, if j u = c then G (t2_setWire u b j) else 0) =
          ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
      intro c
      rw [Fintype.sum_equiv
        ⟨t2_swapBit u c b, t2_swapBit u c b, t2_swapBit_invol u c b, t2_swapBit_invol u c b⟩
        _ (fun j' => if j' u = b then G j' else 0)]
      intro j; dsimp only [Equiv.coe_fn_mk]
      by_cases hj : j u = c
      · have hj' : t2_swapBit u c b j u = b := (t2_swapBit_apply_eq_iff u c b j).2 hj
        have hset : t2_setWire u b j = t2_swapBit u c b j := by simp [t2_swapBit, hj]
        simp [hj, hj', hset]
      · have hj' : t2_swapBit u c b j u ≠ b := fun h => hj ((t2_swapBit_apply_eq_iff u c b j).1 h)
        simp [hj, hj']
    simp_rw [hconst, ← Finset.sum_mul, t2_sum_bool_mul_star hv, one_mul]
  calc
    (∑ j : Qubits a, (∑ b : Bool, G (t2_setWire u b j)) * v (j u) * star (v (j u)))
      = ∑ b : Bool, ∑ j : Qubits a, G (t2_setWire u b j) * (v (j u) * star (v (j u))) := by
          simp_rw [mul_assoc, Finset.sum_mul]; exact Finset.sum_comm
    _ = ∑ b : Bool, ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
          refine Finset.sum_congr rfl (fun b _ => hsplit b)
    _ = ∑ j' : Qubits a, ∑ b : Bool, if j' u = b then G j' else 0 := Finset.sum_comm
    _ = ∑ j' : Qubits a, G j' := by
          refine Finset.sum_congr rfl (fun j' _ => by rw [Fintype.sum_bool]; cases j' u <;> simp)

private noncomputable def s3_syncBank (n d a_comp m_ref : ℕ) (bank' : s3_Bank d) :
    (m : ℕ) → m + 3 < d →
    Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ →
    Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ
  | 0, hm, σ =>
      let v : Fin d := ⟨3, hm⟩
      t2_traceAndSetWire (s3_spareWire n d a_comp v) (s3_bankVec d bank' v) σ
  | m' + 1, hm, σ =>
      let v : Fin d := ⟨m' + 4, hm⟩
      t2_traceAndSetWire (s3_spareWire n d a_comp v) (s3_bankVec d bank' v)
        (s3_syncBank n d a_comp m_ref bank' m' (by omega) σ)

private theorem s3_syncBank_comm_embedOp
    {k n d a_comp m_ref : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin (s3_N n d a_comp))
    (bank' : s3_Bank d) :
    ∀ (m : ℕ) (hm : m + 3 < d),
      (∀ v : Fin d, 3 ≤ v.1 → v.1 ≤ m + 3 → s3_spareWire n d a_comp v ∉ Set.range w) →
      ∀ (σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ),
      s3_syncBank n d a_comp m_ref bank' m hm (t2_unitConj (embedOp M w) σ) =
        t2_unitConj (embedOp M w) (s3_syncBank n d a_comp m_ref bank' m hm σ)
  | 0, hm, hw, σ =>
      (t2_traceAndSetWire_unitConj_embedOp M w (hw ⟨3, hm⟩ (by simp) (by simp)) _ σ).symm
  | m' + 1, hm, hw, σ => by
      dsimp only [s3_syncBank]
      rw [s3_syncBank_comm_embedOp M w bank' m' (by omega)
        (fun v hv1 hv2 => hw v hv1 (by omega)) σ]
      exact (t2_traceAndSetWire_unitConj_embedOp M w
        (hw ⟨m' + 4, hm⟩ (by simp) (by simp)) _ _).symm

private theorem s3_syncBank_comm_wire (n d a_comp m_ref : ℕ) {q : Fin (s3_N n d a_comp)}
    (bank' : s3_Bank d) :
    ∀ (m : ℕ) (hm : m + 3 < d),
      (∀ v : Fin d, 3 ≤ v.1 → v.1 ≤ m + 3 → q ≠ s3_spareWire n d a_comp v) →
      ∀ (uvec : Bool → ℂ)
      (σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ),
      s3_syncBank n d a_comp m_ref bank' m hm (t2_traceAndSetWire q uvec σ) =
        t2_traceAndSetWire q uvec (s3_syncBank n d a_comp m_ref bank' m hm σ)
  | 0, hm, hq, uvec, σ =>
      s3_t2_traceAndSetWire_comm (hq ⟨3, hm⟩ (by simp) (by simp)).symm _ uvec σ
  | m' + 1, hm, hq, uvec, σ => by
      dsimp only [s3_syncBank]
      rw [s3_syncBank_comm_wire n d a_comp m_ref bank' m' (by omega)
        (fun v hv1 hv2 => hq v hv1 (by omega)) uvec σ]
      exact s3_t2_traceAndSetWire_comm (hq ⟨m' + 4, hm⟩ (by simp) (by simp)).symm _ uvec _

private theorem s3_syncBank_preserves_other_pure
    {n d a_comp m_ref : ℕ} (bank' : s3_Bank d) {q : Fin (s3_N n d a_comp)} :
    ∀ (m : ℕ) (hm : m + 3 < d),
      (∀ v : Fin d, 3 ≤ v.1 → v.1 ≤ m + 3 → q ≠ s3_spareWire n d a_comp v) →
      ∀ (uvec : Bool → ℂ)
      {σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ},
      t2_HasPureWire q uvec σ →
      t2_HasPureWire q uvec (s3_syncBank n d a_comp m_ref bank' m hm σ)
  | 0, hm, hq, uvec, σ, hp =>
      t2_hasPureWire_traceAndSet_other (hq ⟨3, hm⟩ (by simp) (by simp)).symm _ _ hp
  | m' + 1, hm, hq, uvec, σ, hp => by
      dsimp only [s3_syncBank]
      have ih := s3_syncBank_preserves_other_pure bank' m' (by omega)
        (fun v hv1 hv2 => hq v hv1 (by omega)) uvec hp
      exact t2_hasPureWire_traceAndSet_other (hq ⟨m' + 4, hm⟩ (by simp) (by simp)).symm _ _ ih

private theorem s3_syncBank_partialTraceAnc
    {n d a_comp m_ref : ℕ} (bank' : s3_Bank d) :
    ∀ (m : ℕ) (hm : m + 3 < d)
      (σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ),
      t2_partialTraceAnc (s3_syncBank n d a_comp m_ref bank' m hm σ) = t2_partialTraceAnc σ
  | 0, hm, σ => by
      dsimp only [s3_syncBank, s3_spareWire, s3_copy2Emb]
      exact s3_partialTraceAnc_traceAndSetWire _ _ (s3_norm_sq_bankVec d bank' ⟨3, hm⟩) σ
  | m' + 1, hm, σ => by
      dsimp only [s3_syncBank]
      change t2_partialTraceAnc
        (t2_traceAndSetWire (Fin.natAdd n (s3_copy2Emb d a_comp (Fin.castAdd a_comp ⟨m' + 4, hm⟩)))
          (s3_bankVec d bank' ⟨m' + 4, hm⟩) _) = _
      rw [s3_partialTraceAnc_traceAndSetWire _ _ (s3_norm_sq_bankVec d bank' ⟨m' + 4, hm⟩),
        s3_syncBank_partialTraceAnc bank' m' (by omega) σ]

private theorem s3_syncBank_isDensityOperator
    {n d a_comp m_ref : ℕ} (bank' : s3_Bank d) :
    ∀ (m : ℕ) (hm : m + 3 < d)
      {σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ},
      WildeQIT.IsDensityOperator σ →
      WildeQIT.IsDensityOperator (s3_syncBank n d a_comp m_ref bank' m hm σ)
  | 0, hm, σ, hσ =>
      s3_t2_traceAndSetWire_isDensityOperator _ _ (s3_norm_sq_bankVec d bank' ⟨3, hm⟩) hσ
  | m' + 1, hm, σ, hσ => by
      dsimp only [s3_syncBank]
      exact s3_t2_traceAndSetWire_isDensityOperator _ _ (s3_norm_sq_bankVec d bank' ⟨m' + 4, hm⟩)
        (s3_syncBank_isDensityOperator bank' m' (by omega) hσ)

private theorem s3_syncBank_preserves_HasAncStateLe
    {n d a_comp m_ref : ℕ} (bank bank' : s3_Bank d) :
    ∀ (m : ℕ) (hm : m + 3 < d),
      (∀ v : Fin d, v.1 < 3 ∨ m + 3 < v.1 → bank' v = bank v) →
      ∀ {σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ},
      s3_HasAncStateLe n d a_comp (d - 1) bank σ →
      s3_HasAncStateLe n d a_comp (d - 1) bank' (s3_syncBank n d a_comp m_ref bank' m hm σ)
  | 0, hm, hagree, σ, hanc => by
      dsimp only [s3_syncBank]
      refine ⟨fun v hv => ?_, fun v hv => ?_, fun t ht => ?_⟩
      · exact t2_hasPureWire_traceAndSet_other (s3_catWire_ne_spareWire n d a_comp v ⟨3, hm⟩).symm
          _ _ (hanc.1 v hv)
      · by_cases hv3 : v.1 = 3
        · have hv_eq : v = ⟨3, hm⟩ := Fin.ext hv3
          subst hv_eq
          exact t2_hasPureWire_traceAndSet_self _ _ (s3_norm_sq_bankVec d bank' ⟨3, hm⟩) σ
        · have hne_w : s3_spareWire n d a_comp ⟨3, hm⟩ ≠ s3_spareWire n d a_comp v := by
            intro h; rw [s3_spareWire_inj] at h; exact hv3 (by rw [← h])
          have hdisj : v.1 < 3 ∨ 0 + 3 < v.1 := by omega
          have heqb := hagree v hdisj
          have hp : t2_HasPureWire (s3_spareWire n d a_comp v) (s3_bankVec d bank' v) σ := by
            simpa [s3_bankVec, heqb] using hanc.2.1 v hv
          exact t2_hasPureWire_traceAndSet_other hne_w _ _ hp
      · exact t2_hasPureWire_traceAndSet_other (s3_spareWire_ne_scratchWire n d a_comp ⟨3, hm⟩ t)
          _ _ (hanc.2.2 t ht)
  | m' + 1, hm, hagree, σ, hanc => by
      dsimp only [s3_syncBank]
      let bank_mid : s3_Bank d := fun v => if 3 ≤ v.1 ∧ v.1 ≤ m' + 3 then bank' v else bank v
      have hsync_eq : s3_syncBank n d a_comp m_ref bank' m' (by omega) σ =
          s3_syncBank n d a_comp m_ref bank_mid m' (by omega) σ := by
        have hgen : ∀ (k : ℕ) (hk : k + 3 < d), k ≤ m' →
            s3_syncBank n d a_comp m_ref bank' k hk σ =
            s3_syncBank n d a_comp m_ref bank_mid k hk σ := by
          intro k hk hle
          induction k with
          | zero =>
              have hbm : bank_mid ⟨3, hk⟩ = bank' ⟨3, hk⟩ := by
                simp only [bank_mid]; rw [if_pos ⟨le_rfl, by omega⟩]
              simp [s3_syncBank, s3_bankVec, hbm]
          | succ j ihj =>
              dsimp only [s3_syncBank]
              rw [ihj (by omega) (by omega)]
              have hbm : bank_mid ⟨j + 4, hk⟩ = bank' ⟨j + 4, hk⟩ := by
                simp only [bank_mid]; rw [if_pos ⟨by omega, by omega⟩]
              simp [s3_bankVec, hbm]
        exact hgen m' (by omega) le_rfl
      have hmid_anc : s3_HasAncStateLe n d a_comp (d - 1) bank_mid
          (s3_syncBank n d a_comp m_ref bank' m' (by omega) σ) := by
        rw [hsync_eq]
        exact s3_syncBank_preserves_HasAncStateLe bank bank_mid m' (by omega)
          (fun v hv => by
            dsimp only [bank_mid]
            rw [if_neg (by omega)]) hanc
      refine ⟨fun v hv => ?_, fun v hv => ?_, fun t ht => ?_⟩
      · exact t2_hasPureWire_traceAndSet_other
          (s3_catWire_ne_spareWire n d a_comp v ⟨m' + 4, hm⟩).symm _ _ (hmid_anc.1 v hv)
      · by_cases hveq : v.1 = m' + 4
        · have hv_eq : v = ⟨m' + 4, hm⟩ := Fin.ext hveq
          subst hv_eq
          exact t2_hasPureWire_traceAndSet_self _ _ (s3_norm_sq_bankVec d bank' ⟨m' + 4, hm⟩) _
        · have hne_w : s3_spareWire n d a_comp ⟨m' + 4, hm⟩ ≠ s3_spareWire n d a_comp v := by
            intro h; rw [s3_spareWire_inj] at h; exact hveq (by rw [← h])
          have heqb : bank_mid v = bank' v := by
            dsimp only [bank_mid]
            by_cases h1 : 3 ≤ v.1 ∧ v.1 ≤ m' + 3
            · rw [if_pos h1]
            · rw [if_neg h1]
              exact (hagree v (by omega)).symm
          have hp : t2_HasPureWire (s3_spareWire n d a_comp v) (s3_bankVec d bank' v)
              (s3_syncBank n d a_comp m_ref bank' m' (by omega) σ) := by
            simpa [s3_bankVec, heqb] using hmid_anc.2.1 v hv
          exact t2_hasPureWire_traceAndSet_other hne_w _ _ hp
      · exact t2_hasPureWire_traceAndSet_other
          (s3_spareWire_ne_scratchWire n d a_comp ⟨m' + 4, hm⟩ t) _ _ (hmid_anc.2.2 t ht)

private noncomputable def s3_compileRot
    (resetFalse resetTrue : Circuit CliffordT 1)
    (half1 half2 : Circuit CliffordT 4)
    (n d a_comp : ℕ) :
    (m : ℕ) → (hm : m + 3 < d) →
    (target : Fin (s3_N n d a_comp)) → (htarg : s3_ValidTarget n d a_comp (m + 3) target) →
    ℕ → s3_Bank d → (ℕ → s3_Bank d → AdaptiveCircuit CliffordT (s3_N n d a_comp)) →
    AdaptiveCircuit CliffordT (s3_N n d a_comp)
  | 0, hm, target, htarg, iFuel, bank, cont =>
      let u : Fin d := ⟨3, hm⟩
      if bank u then
        match iFuel with
        | 0 => .done
        | f + 1 =>
            let bank' := Function.update bank u false
            let hne := s3_targ_ne_spare n d a_comp 3 target u htarg
            let w1 := s3_w1 (s3_spareWire n d a_comp u)
            .gate (cnotApp t2_cnot_mem_cliffordT target (s3_spareWire n d a_comp u) hne)
              (.measure (s3_spareWire n d a_comp u) fun out =>
                match out with
                | false => t2_prependCircuit (s3_liftCircuit w1 resetFalse) (cont f bank')
                | true => t2_prependCircuit (s3_liftCircuit w1 resetTrue)
                    (.gate (app1 gateT t2_gateT_mem target) (cont f bank')))
      else
        let bank_mid := Function.update bank u true
        let w4 := s3_w4 n d a_comp 3 hm target htarg
        t2_prependCircuit (s3_liftCircuit w4 half1)
          (.gate (app1 gateT t2_gateT_mem (s3_scratchWire n d a_comp u))
            (t2_prependCircuit (s3_liftCircuit w4 half2) (cont iFuel bank_mid)))
  | m' + 1, hm, target, htarg, iFuel, bank, cont =>
      let u : Fin d := ⟨m' + 4, hm⟩
      if bank u then
        match iFuel with
        | 0 => .done
        | f + 1 =>
            let bank' := Function.update bank u false
            let hne := s3_targ_ne_spare n d a_comp (m' + 4) target u htarg
            let w1 := s3_w1 (s3_spareWire n d a_comp u)
            let hm' : m' + 3 < d := by omega
            let htarg' : s3_ValidTarget n d a_comp (m' + 3) target := s3_ValidTarget_pred htarg
            .gate (cnotApp t2_cnot_mem_cliffordT target (s3_spareWire n d a_comp u) hne)
              (.measure (s3_spareWire n d a_comp u) fun out =>
                match out with
                | false => t2_prependCircuit (s3_liftCircuit w1 resetFalse) (cont f bank')
                | true => t2_prependCircuit (s3_liftCircuit w1 resetTrue)
                    (s3_compileRot resetFalse resetTrue half1 half2 n d a_comp m' hm'
                      target htarg' f bank' cont))
      else
        let bank_mid := Function.update bank u true
        let w4 := s3_w4 n d a_comp (m' + 4) hm target htarg
        let hm' : m' + 3 < d := by omega
        let htarg_s : s3_ValidTarget n d a_comp (m' + 3) (s3_scratchWire n d a_comp u) :=
          s3_ValidTarget_scratch n d a_comp (m' + 3) hm
        t2_prependCircuit (s3_liftCircuit w4 half1)
          (s3_compileRot resetFalse resetTrue half1 half2 n d a_comp m' hm'
            (s3_scratchWire n d a_comp u) htarg_s iFuel bank_mid
            (fun iFuel' bank' => t2_prependCircuit (s3_liftCircuit w4 half2) (cont iFuel' bank')))

private theorem s3_compileRot_maxGates
    (resetFalse resetTrue : Circuit CliffordT 1)
    (half1 half2 : Circuit CliffordT 4)
    (hrF : resetFalse.size ≤ 1) (hrT : resetTrue.size ≤ 5)
    (hh1 : half1.size ≤ 38) (hh2 : half2.size ≤ 36)
    (n d a_comp : ℕ) :
    ∀ (m : ℕ) (hm : m + 3 < d)
      (target : Fin (s3_N n d a_comp)) (htarg : s3_ValidTarget n d a_comp (m + 3) target)
      (iFuel : ℕ) (bank : s3_Bank d)
      (cont : ℕ → s3_Bank d → AdaptiveCircuit CliffordT (s3_N n d a_comp))
      (K_base : ℕ),
      (∀ f' b', (cont f' b').maxGates ≤ K_base + 75 * s3_pot f' b') →
      (s3_compileRot resetFalse resetTrue half1 half2 n d a_comp m hm
        target htarg iFuel bank cont).maxGates ≤ K_base + 75 * s3_pot iFuel bank
  | 0, hm, target, htarg, iFuel, bank, cont, K_base, hcont => by
      dsimp only [s3_compileRot]
      let u : Fin d := ⟨3, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        cases iFuel with
        | zero => simp [AdaptiveCircuit.maxGates]
        | succ f =>
            let bank' := Function.update bank u false
            have hpot : s3_pot f bank' + 1 = s3_pot (f + 1) bank := by
              dsimp only [s3_pot, bank']
              rw [s3_emptyCount_update_false bank u hbank]; omega
            simp only [AdaptiveCircuit.maxGates, t2_prependCircuit_maxGates, s3_liftCircuit_size]
            have hf := hcont f bank'
            dsimp only [bank'] at hf hpot
            have hle_max :
                max (resetFalse.size + (cont f (Function.update bank u false)).maxGates)
                  (resetTrue.size + (1 + (cont f (Function.update bank u false)).maxGates)) ≤
                K_base + 75 * s3_pot f (Function.update bank u false) + 6 :=
              max_le (by omega) (by omega)
            dsimp only [u] at hle_max hpot
            omega
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        have hpot : s3_pot iFuel bank_mid + 1 = s3_pot iFuel bank := by
          dsimp only [s3_pot, bank_mid]
          have he := s3_emptyCount_update_true bank u hbf
          omega
        simp only [t2_prependCircuit_maxGates, AdaptiveCircuit.maxGates, s3_liftCircuit_size]
        have hm' := hcont iFuel bank_mid
        dsimp only [bank_mid, u] at hm' hpot
        omega
  | m' + 1, hm, target, htarg, iFuel, bank, cont, K_base, hcont => by
      dsimp only [s3_compileRot]
      let u : Fin d := ⟨m' + 4, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        cases iFuel with
        | zero => simp [AdaptiveCircuit.maxGates]
        | succ f =>
            let bank' := Function.update bank u false
            have hpot : s3_pot f bank' + 1 = s3_pot (f + 1) bank := by
              dsimp only [s3_pot, bank']
              rw [s3_emptyCount_update_false bank u hbank]; omega
            have ih := s3_compileRot_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
              n d a_comp m' (by omega) target (s3_ValidTarget_pred htarg) f bank' cont K_base hcont
            simp only [AdaptiveCircuit.maxGates, t2_prependCircuit_maxGates, s3_liftCircuit_size]
            have hf := hcont f bank'
            have hmax : max (resetFalse.size + (cont f bank').maxGates)
                (resetTrue.size +
                  (s3_compileRot resetFalse resetTrue half1 half2 n d a_comp m' (by omega)
                    target (s3_ValidTarget_pred htarg) f bank' cont).maxGates) ≤
                K_base + 75 * s3_pot f bank' + 5 := max_le (by omega) (by omega)
            dsimp only [bank', u] at hmax hpot
            omega
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        let w4 := s3_w4 n d a_comp (m' + 4) hm target htarg
        have hpot : s3_pot iFuel bank_mid + 1 = s3_pot iFuel bank := by
          dsimp only [s3_pot, bank_mid]
          have he := s3_emptyCount_update_true bank u hbf
          omega
        let cont' : ℕ → s3_Bank d → AdaptiveCircuit CliffordT (s3_N n d a_comp) :=
          fun iFuel' bank' => t2_prependCircuit (s3_liftCircuit w4 half2) (cont iFuel' bank')
        have hcont' : ∀ f' b', (cont' f' b').maxGates ≤ (K_base + 36) + 75 * s3_pot f' b' := by
          intro f' b'
          dsimp only [cont']
          rw [t2_prependCircuit_maxGates, s3_liftCircuit_size]
          have := hcont f' b'; omega
        have ih := s3_compileRot_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
          n d a_comp m' (by omega) (s3_scratchWire n d a_comp u)
          (s3_ValidTarget_scratch n d a_comp (m' + 3) hm) iFuel bank_mid cont' (K_base + 36) hcont'
        rw [t2_prependCircuit_maxGates, s3_liftCircuit_size]
        dsimp only [cont', bank_mid, w4, u] at ih hpot
        omega

private noncomputable def s3_binomErr (f R : ℕ) : ℝ :=
  2 * ((∑ k ∈ Finset.range R, (f.choose k : ℝ)) / (2 : ℝ) ^ f)

private theorem s3_binomErr_nonneg (f R : ℕ) : 0 ≤ s3_binomErr f R := by
  dsimp only [s3_binomErr]; positivity

private theorem s3_binomErr_mono_right (f : ℕ) {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) :
    s3_binomErr f R₁ ≤ s3_binomErr f R₂ := by
  dsimp only [s3_binomErr]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hR) (fun _ _ _ => by positivity)

private theorem s3_binomErr_zero_fuel (R : ℕ) : s3_binomErr 0 (R + 1) = 2 := by
  dsimp only [s3_binomErr]
  rw [Finset.sum_range_succ']
  have hzero : (∑ k ∈ Finset.range R, ((0 : ℕ).choose (k + 1) : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [Nat.choose_eq_zero_of_lt]
  rw [hzero, Nat.choose_zero_right]
  norm_num

private theorem s3_binomErr_pascal (f R : ℕ) :
    (1 / 2 : ℝ) * s3_binomErr f R + (1 / 2 : ℝ) * s3_binomErr f (R + 1) =
      s3_binomErr (f + 1) (R + 1) := by
  dsimp only [s3_binomErr]
  have hsplit : (∑ k ∈ Finset.range (R + 1), (f.choose k : ℝ)) =
      (f.choose 0 : ℝ) + ∑ k ∈ Finset.range R, (f.choose (k + 1) : ℝ) := by
    rw [Finset.sum_range_succ', add_comm]
  have hcomb : (∑ k ∈ Finset.range R, (f.choose k : ℝ)) +
        ∑ k ∈ Finset.range (R + 1), (f.choose k : ℝ) =
      ∑ k ∈ Finset.range (R + 1), ((f + 1).choose k : ℝ) := by
    rw [hsplit]
    have hsucc : (∑ k ∈ Finset.range R, (f.choose k : ℝ)) +
          ∑ k ∈ Finset.range R, (f.choose (k + 1) : ℝ) =
        ∑ k ∈ Finset.range R, ((f + 1).choose (k + 1) : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact_mod_cast (Nat.choose_succ_succ f k).symm
    have h0 : (f.choose 0 : ℝ) = ((f + 1).choose 0 : ℝ) := by simp
    calc (∑ k ∈ Finset.range R, (f.choose k : ℝ)) +
          ((f.choose 0 : ℝ) + ∑ k ∈ Finset.range R, (f.choose (k + 1) : ℝ))
        = (f.choose 0 : ℝ) + ((∑ k ∈ Finset.range R, (f.choose k : ℝ)) +
            ∑ k ∈ Finset.range R, (f.choose (k + 1) : ℝ)) := by ring
      _ = ((f + 1).choose 0 : ℝ) + ∑ k ∈ Finset.range R, ((f + 1).choose (k + 1) : ℝ) := by
          rw [h0, hsucc]
      _ = ∑ k ∈ Finset.range (R + 1), ((f + 1).choose k : ℝ) := by
          rw [Finset.sum_range_succ', add_comm]
  have hpow : (2 : ℝ) ^ (f + 1) = 2 * (2 : ℝ) ^ f := by rw [pow_succ']
  rw [hpow, ← hcomb]
  ring

private theorem s3_compileRot_close
    (resetFalse resetTrue : Circuit CliffordT 1)
    (half1 half2 : Circuit CliffordT 4)
    (hstep :
      ∀ (N m_ref : ℕ) (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank) (θ : ℝ)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        t2_HasPureWire w_bank (resourceVec θ) σ →
        let w1_bank : Fin 1 ↪ Fin N := ⟨fun _ => w_bank, fun i j _ => Subsingleton.elim i j⟩
        let g_cnot := cnotApp t2_cnot_mem_cliffordT w_targ w_bank hne
        let σ_cnot := t2_unitConj (embedOp g_cnot.gate.mat g_cnot.wires) σ
        let P (b : Bool) := AdaptiveCircuit.proj w_bank b
        t2_unitConj (embedOp resetFalse.unitary w1_bank) (t2_unitConj (P false) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t2_unitConj (t2_rotOnWire θ w_targ) (t2_traceAndSetWire w_bank plusVec σ) ∧
        t2_unitConj (embedOp resetTrue.unitary w1_bank) (t2_unitConj (P true) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t2_unitConj (t2_rotOnWire (-θ) w_targ) (t2_traceAndSetWire w_bank plusVec σ))
    (hsplit :
      ∀ (N m_ref : ℕ) (w : Fin 4 ↪ Fin N) (θ : ℝ)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        t2_HasPureWire (w 0) (resourceVec θ) σ →
        t2_HasPureWire (w 2) plusVec σ →
        t2_HasPureWire (w 3) (basisVec false) σ →
        t2_unitConj (embedOp half2.unitary w)
          (t2_unitConj (t2_rotOnWire (2 * θ) (w 3))
            (t2_unitConj (embedOp half1.unitary w) σ)) =
          t2_unitConj (t2_rotOnWire θ (w 1))
            (t2_traceAndSetWire (w 2) (resourceVec θ) σ))
    (n d a_comp : ℕ) :
    ∀ (m : ℕ) (hm : m + 3 < d)
      (target : Fin (s3_N n d a_comp)) (htarg : s3_ValidTarget n d a_comp (m + 3) target)
      (iFuel : ℕ) (bank : s3_Bank d)
      (cont : ℕ → s3_Bank d → AdaptiveCircuit CliffordT (s3_N n d a_comp))
      (m_ref : ℕ)
      (σ : Matrix (Fin m_ref × Qubits (s3_N n d a_comp)) (Fin m_ref × Qubits (s3_N n d a_comp)) ℂ)
      (target_mat : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ)
      (R : ℕ),
      WildeQIT.IsDensityOperator σ →
      s3_HasAncStateLe n d a_comp (m + 3) bank σ →
      WildeQIT.IsDensityOperator target_mat →
      (∀ (f' : ℕ), f' ≤ iFuel → ∀ (bank' : s3_Bank d),
        (∀ v : Fin d, v.1 < 3 ∨ m + 3 < v.1 → bank' v = bank v) →
        WildeQIT.traceDist
          (t2_partialTraceAnc ((cont f' bank').channelRef m_ref
            (t2_unitConj (t2_rotOnWire (s3_θ (m + 3)) target)
              (s3_syncBank n d a_comp m_ref bank' m hm σ))))
          target_mat ≤ s3_binomErr f' R) →
      WildeQIT.traceDist
        (t2_partialTraceAnc
          ((s3_compileRot resetFalse resetTrue half1 half2 n d a_comp m hm
            target htarg iFuel bank cont).channelRef m_ref σ))
        target_mat ≤ s3_binomErr iFuel (R + 1)
  | 0, hm, target, htarg, iFuel, bank, cont, m_ref, σ, target_mat, R, hσ, hanc, htarg_dens, hcont => by
      dsimp only [s3_compileRot]
      let u : Fin d := ⟨3, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        cases iFuel with
        | zero =>
            have hdone :
                ((AdaptiveCircuit.done : AdaptiveCircuit CliffordT (s3_N n d a_comp)).channelRef m_ref σ) =
                σ := by
              simp [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
            rw [hdone, s3_binomErr_zero_fuel R]
            exact t2_traceDist_density_le_two (t2_isDensityOperator_partialTraceAnc hσ) htarg_dens
        | succ f =>
            let bank' := Function.update bank u false
            have hne := s3_targ_ne_spare n d a_comp 3 target u htarg
            have hpure_u : t2_HasPureWire (s3_spareWire n d a_comp u) (resourceVec (s3_θ 3)) σ := by
              have h := hanc.2.1 u (by simp [u])
              dsimp only [s3_bankVec] at h
              rw [hbank, if_pos rfl] at h
              exact h
            have hst := hstep (s3_N n d a_comp) m_ref target (s3_spareWire n d a_comp u) hne (s3_θ 3) σ hpure_u
            dsimp only at hst
            have hsync_eq :
                s3_syncBank n d a_comp m_ref bank' 0 hm σ =
                t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ := by
              dsimp only [s3_syncBank, s3_bankVec]
              have hbu : bank' u = false := Function.update_self u false bank
              simpa [u, bank', hbu]
            have hagree : ∀ v : Fin d, v.1 < 3 ∨ 0 + 3 < v.1 → bank' v = bank v := by
              intro v hv
              have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv
              exact Function.update_of_ne hne_vu false bank
            let σ_F := t2_unitConj (t2_rotOnWire (s3_θ 3) target)
              (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ)
            let σ_T := t2_unitConj (t2_rotOnWire (s3_θ 2) target)
              (t2_unitConj (t2_rotOnWire (-s3_θ 3) target)
                (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ))
            have hσ_T_eq : σ_T = σ_F := by
              dsimp only [σ_T, σ_F]
              rw [t2_unitConj_mul, s3_rotOnWire_two_add_neg 2 target]
            have hσ_F_eq : σ_F = t2_unitConj (t2_rotOnWire (s3_θ 3) target)
                (s3_syncBank n d a_comp m_ref bank' 0 hm σ) := by
              rw [hsync_eq]
            have hσF_dens : WildeQIT.IsDensityOperator σ_F :=
              t2_isDensityOperator_unitConj (t2_rotOnWire_isUnitary _ _)
                (s3_t2_traceAndSetWire_isDensityOperator _ _ t2_norm_sq_plusVec hσ)
            have hch :
                t2_partialTraceAnc
                  ((AdaptiveCircuit.gate (cnotApp t2_cnot_mem_cliffordT target (s3_spareWire n d a_comp u) hne)
                    (.measure (s3_spareWire n d a_comp u) fun out =>
                      match out with
                      | false => t2_prependCircuit (s3_liftCircuit (s3_w1 (s3_spareWire n d a_comp u)) resetFalse) (cont f bank')
                      | true => t2_prependCircuit (s3_liftCircuit (s3_w1 (s3_spareWire n d a_comp u)) resetTrue)
                          (.gate (app1 gateT t2_gateT_mem target) (cont f bank')))).channelRef m_ref σ) =
                ((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) +
                ((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) := by
              rw [t2_channelRef_gate, t2_channelRef_measure,
                s3_channelRef_prependCircuit, s3_channelRef_prependCircuit,
                t2_channelRef_gate, s3_liftCircuit_unitary, s3_liftCircuit_unitary]
              dsimp only [s3_w1]
              rw [hst.1, hst.2, t2_channelRef_smul]
              have hT_gate : t2_unitConj (embedOp (app1 gateT t2_gateT_mem target).gate.mat
                  (app1 gateT t2_gateT_mem target).wires)
                  (((1 / 2 : ℝ) : ℂ) • t2_unitConj (t2_rotOnWire (-s3_θ 3) target)
                    (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ)) =
                  ((1 / 2 : ℝ) : ℂ) • σ_T := by
                rw [s3_gateT_embedOp_eq_rotOnWire]
                simp only [t2_unitConj, Matrix.mul_smul, Matrix.smul_mul, σ_T]
              rw [hT_gate, t2_channelRef_smul, t2_partialTraceAnc_add,
                t2_partialTraceAnc_smul, t2_partialTraceAnc_smul, hσ_T_eq]
            rw [hch]
            have hsub :
                (((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) +
                  ((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F)) - target_mat =
                ((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) +
                ((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) := by
              have hhalf : ((1 / 2 : ℝ) : ℂ) • target_mat + ((1 / 2 : ℝ) : ℂ) • target_mat = target_mat := by
                rw [← add_smul]; norm_num
              conv_lhs => rhs; rw [← hhalf]
              simp only [smul_sub]; abel
            have hHerm : (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat).IsHermitian :=
              (t2_isHermitian_partialTraceAnc
                (t2_channelRef_isHermitian _ hσF_dens.1.isHermitian)).sub htarg_dens.1.isHermitian
            have hdist := hcont f (Nat.le_succ f) bank' hagree
            rw [← hσ_F_eq] at hdist
            have hle1 : WildeQIT.traceDist (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F)) target_mat ≤
                s3_binomErr f (R + 1) :=
              le_trans hdist (s3_binomErr_mono_right f (Nat.le_succ R))
            rw [WildeQIT.traceDist, hsub]
            have hadd := t2_traceNorm_add_le
              (t2_isHermitian_real_smul (1 / 2 : ℝ) hHerm)
              (t2_isHermitian_real_smul (1 / 2 : ℝ) hHerm)
            rw [t2_traceNorm_smul_of_nonneg (by norm_num) hHerm] at hadd
            calc WildeQIT.traceNorm
                  (((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) +
                    ((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat))
                ≤ (1 / 2 : ℝ) * WildeQIT.traceNorm (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) +
                  (1 / 2 : ℝ) * WildeQIT.traceNorm (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) := hadd
              _ ≤ (1 / 2 : ℝ) * s3_binomErr f R + (1 / 2 : ℝ) * s3_binomErr f (R + 1) :=
                  add_le_add (mul_le_mul_of_nonneg_left hdist (by norm_num))
                    (mul_le_mul_of_nonneg_left hle1 (by norm_num))
              _ = s3_binomErr (f + 1) (R + 1) := s3_binomErr_pascal f R
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        let w4 := s3_w4 n d a_comp 3 hm target htarg
        have hw0 : t2_HasPureWire (w4 0) (resourceVec (s3_θ 3)) σ := by
          have h := hanc.1 u (by simp [u])
          exact h
        have hw2 : t2_HasPureWire (w4 2) plusVec σ := by
          have h := hanc.2.1 u (by simp [u])
          dsimp only [s3_bankVec] at h
          rw [hbf] at h
          exact h
        have hw3 : t2_HasPureWire (w4 3) (basisVec false) σ := hanc.2.2 u (by simp [u])
        have hhalv := hsplit (s3_N n d a_comp) m_ref w4 (s3_θ 3) σ hw0 hw2 hw3
        have hagree : ∀ v : Fin d, v.1 < 3 ∨ 0 + 3 < v.1 → bank_mid v = bank v := by
          intro v hv; have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv
          exact Function.update_of_ne hne_vu true bank
        have hsync_eq :
            s3_syncBank n d a_comp m_ref bank_mid 0 hm σ =
            t2_traceAndSetWire (s3_spareWire n d a_comp u) (resourceVec (s3_θ 3)) σ := by
          dsimp only [s3_syncBank, s3_bankVec]
          have hbu : bank_mid u = true := Function.update_self u true bank
          simpa [u, bank_mid, hbu]
        rw [s3_channelRef_prependCircuit, t2_channelRef_gate, s3_channelRef_prependCircuit,
          s3_liftCircuit_unitary, s3_liftCircuit_unitary]
        have hT_w4 : embedOp (app1 gateT t2_gateT_mem (s3_scratchWire n d a_comp u)).gate.mat
            (app1 gateT t2_gateT_mem (s3_scratchWire n d a_comp u)).wires =
            t2_rotOnWire (2 * s3_θ 3) (w4 3) := by
          rw [s3_gateT_embedOp_eq_rotOnWire, s3_two_mul_θ_succ 2]
          rfl
        rw [hT_w4, hhalv]
        change WildeQIT.traceDist
          (t2_partialTraceAnc ((cont iFuel bank_mid).channelRef m_ref
            (t2_unitConj (t2_rotOnWire (s3_θ 3) target)
              (t2_traceAndSetWire (s3_spareWire n d a_comp u) (resourceVec (s3_θ 3)) σ))))
          target_mat ≤ s3_binomErr iFuel (R + 1)
        rw [← hsync_eq]
        exact le_trans (hcont iFuel le_rfl bank_mid hagree)
          (s3_binomErr_mono_right iFuel (Nat.le_succ R))
  | m' + 1, hm, target, htarg, iFuel, bank, cont, m_ref, σ, target_mat, R, hσ, hanc, htarg_dens, hcont => by
      dsimp only [s3_compileRot]
      let u : Fin d := ⟨m' + 4, hm⟩
      by_cases hbank : bank u = true
      · rw [if_pos hbank]
        cases iFuel with
        | zero =>
            have hdone :
                ((AdaptiveCircuit.done : AdaptiveCircuit CliffordT (s3_N n d a_comp)).channelRef m_ref σ) =
                σ := by
              simp [AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
            rw [hdone, s3_binomErr_zero_fuel R]
            exact t2_traceDist_density_le_two (t2_isDensityOperator_partialTraceAnc hσ) htarg_dens
        | succ f =>
            let bank' := Function.update bank u false
            have hne := s3_targ_ne_spare n d a_comp (m' + 4) target u htarg
            have hpure_u :
                t2_HasPureWire (s3_spareWire n d a_comp u) (resourceVec (s3_θ (m' + 4))) σ := by
              have h := hanc.2.1 u (by simp [u])
              dsimp only [s3_bankVec] at h
              rw [hbank, if_pos rfl] at h
              exact h
            have hst := hstep (s3_N n d a_comp) m_ref target (s3_spareWire n d a_comp u) hne
              (s3_θ (m' + 4)) σ hpure_u
            dsimp only at hst
            have hagree : ∀ v : Fin d, v.1 < 3 ∨ (m' + 1) + 3 < v.1 → bank' v = bank v := by
              intro v hv
              have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv; omega
              exact Function.update_of_ne hne_vu false bank
            have hsync_F :
                s3_syncBank n d a_comp m_ref bank' (m' + 1) hm σ =
                t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ := by
              dsimp only [s3_syncBank]
              have hsync_m' : s3_syncBank n d a_comp m_ref bank' m' (by omega) σ = σ := by
                have hgen : ∀ (k : ℕ) (hk : k + 3 < d), k ≤ m' →
                    s3_syncBank n d a_comp m_ref bank' k hk σ = σ := by
                  intro k hk hle
                  induction k with
                  | zero =>
                      dsimp only [s3_syncBank]
                      have hne_vu : ⟨3, hk⟩ ≠ u := by intro h; have := congrArg Fin.val h; simp [u] at this
                      have heqb : bank' ⟨3, hk⟩ = bank ⟨3, hk⟩ := Function.update_of_ne hne_vu false bank
                      have hv := hanc.2.1 ⟨3, hk⟩ (by simp)
                      simpa [t2_HasPureWire, s3_bankVec, heqb] using hv
                  | succ j ihj =>
                      dsimp only [s3_syncBank]
                      rw [ihj (by omega) (by omega)]
                      have hne_vu : ⟨j + 4, hk⟩ ≠ u := by
                        intro h; have := congrArg Fin.val h; simp [u] at this; omega
                      have heqb : bank' ⟨j + 4, hk⟩ = bank ⟨j + 4, hk⟩ :=
                        Function.update_of_ne hne_vu false bank
                      have hv := hanc.2.1 ⟨j + 4, hk⟩ (by simp; omega)
                      simpa [t2_HasPureWire, s3_bankVec, heqb] using hv
                exact hgen m' (by omega) le_rfl
              rw [hsync_m']
              have hbu : bank' u = false := Function.update_self u false bank
              simp [u, s3_bankVec, bank', hbu]
            let σ_F :=
              t2_unitConj (t2_rotOnWire (s3_θ (m' + 4)) target)
                (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ)
            let σ_T :=
              t2_unitConj (t2_rotOnWire (-s3_θ (m' + 4)) target)
                (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ)
            have hσF_dens : WildeQIT.IsDensityOperator σ_F :=
              t2_isDensityOperator_unitConj (t2_rotOnWire_isUnitary _ _)
                (s3_t2_traceAndSetWire_isDensityOperator _ _ t2_norm_sq_plusVec hσ)
            have hσT_dens : WildeQIT.IsDensityOperator σ_T :=
              t2_isDensityOperator_unitConj (t2_rotOnWire_isUnitary _ _)
                (s3_t2_traceAndSetWire_isDensityOperator _ _ t2_norm_sq_plusVec hσ)
            have hσT_anc : s3_HasAncStateLe n d a_comp (m' + 3) bank' σ_T := by
              have h1 : s3_HasAncStateLe n d a_comp (m' + 3) bank'
                  (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ) := by
                refine ⟨fun v hv => ?_, fun v hv => ?_, fun t ht => ?_⟩
                · exact t2_hasPureWire_traceAndSet_other
                    (s3_catWire_ne_spareWire n d a_comp v u).symm _ _ (hanc.1 v (by omega))
                · have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv
                  have heqb : bank' v = bank v := Function.update_of_ne hne_vu false bank
                  have hne_w : s3_spareWire n d a_comp u ≠ s3_spareWire n d a_comp v :=
                    fun h => hne_vu ((s3_spareWire_inj n d a_comp).mp h).symm
                  simpa [s3_bankVec, heqb] using
                    t2_hasPureWire_traceAndSet_other hne_w _ _ (hanc.2.1 v (by omega))
                · exact t2_hasPureWire_traceAndSet_other
                    (s3_spareWire_ne_scratchWire n d a_comp u t) _ _ (hanc.2.2 t (by omega))
              refine s3_HasAncStateLe_unitConj_embedOp _ _
                (fun v _ => by
                  rintro ⟨i, hi⟩
                  change target = s3_catWire n d a_comp v at hi
                  exact s3_targ_ne_cat n d a_comp (m' + 4) target v htarg hi)
                (fun v _ => by
                  rintro ⟨i, hi⟩
                  change target = s3_spareWire n d a_comp v at hi
                  exact s3_targ_ne_spare n d a_comp (m' + 4) target v htarg hi)
                (fun t ht => by
                  rintro ⟨i, hi⟩
                  change target = s3_scratchWire n d a_comp t at hi
                  exact s3_targ_ne_scratch n d a_comp (m' + 4) target t (by omega) htarg hi)
                h1
            let subT :=
              s3_compileRot resetFalse resetTrue half1 half2 n d a_comp m'
                (by omega) target (s3_ValidTarget_pred htarg) f bank' cont
            have hdist_F :
                WildeQIT.traceDist (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F))
                  target_mat ≤ s3_binomErr f R := by
              have := hcont f (Nat.le_succ f) bank' hagree
              rwa [hsync_F] at this
            have hdist_T :
                WildeQIT.traceDist (t2_partialTraceAnc (subT.channelRef m_ref σ_T))
                  target_mat ≤ s3_binomErr f (R + 1) := by
              refine s3_compileRot_close resetFalse resetTrue half1 half2 hstep hsplit
                n d a_comp m' (by omega) target (s3_ValidTarget_pred htarg)
                f bank' cont m_ref σ_T target_mat R hσT_dens hσT_anc htarg_dens ?_
              intro f'' hf'' bank'' hagree''
              have hagree_outer :
                  ∀ v : Fin d, v.1 < 3 ∨ (m' + 1) + 3 < v.1 → bank'' v = bank v := by
                intro v hv
                rw [hagree'' v (by omega)]
                exact hagree v hv
              have hsync_mid :
                  t2_unitConj (t2_rotOnWire (s3_θ (m' + 3)) target)
                    (s3_syncBank n d a_comp m_ref bank'' m' (by omega) σ_T) =
                  t2_unitConj (t2_rotOnWire (s3_θ ((m' + 1) + 3)) target)
                    (s3_syncBank n d a_comp m_ref bank'' (m' + 1) hm σ) := by
                dsimp only [σ_T]
                have hcomm1 :
                    s3_syncBank n d a_comp m_ref bank'' m' (by omega)
                      (t2_unitConj (t2_rotOnWire (-s3_θ (m' + 4)) target)
                        (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ)) =
                    t2_unitConj (t2_rotOnWire (-s3_θ (m' + 4)) target)
                      (s3_syncBank n d a_comp m_ref bank'' m' (by omega)
                        (t2_traceAndSetWire (s3_spareWire n d a_comp u) plusVec σ)) :=
                  s3_syncBank_comm_embedOp _ _ bank'' m' (by omega)
                    (fun v _ _ => by
                      rintro ⟨i, hi⟩
                      change target = s3_spareWire n d a_comp v at hi
                      exact s3_targ_ne_spare n d a_comp (m' + 4) target v htarg hi) _
                rw [hcomm1, t2_unitConj_mul, s3_rotOnWire_two_add_neg (m' + 3) target,
                  s3_syncBank_comm_wire n d a_comp m_ref bank'' m' (by omega)
                    (fun v _ hv => by
                      intro h
                      rw [s3_spareWire_inj] at h
                      subst h
                      simp [u] at hv)]
                congr 1
                dsimp only [s3_syncBank]
                have hbanku : bank'' u = false := by
                  have h1 := hagree'' u (by right; simp [u])
                  simpa [bank'] using h1
                simpa [u, s3_bankVec, hbanku]
              rw [hsync_mid]
              exact hcont f'' (le_trans hf'' (Nat.le_succ f)) bank'' hagree_outer
            have hch :
                t2_partialTraceAnc
                  ((AdaptiveCircuit.gate (cnotApp t2_cnot_mem_cliffordT target (s3_spareWire n d a_comp u) hne)
                    (.measure (s3_spareWire n d a_comp u) fun out =>
                      match out with
                      | false => t2_prependCircuit (s3_liftCircuit (s3_w1 (s3_spareWire n d a_comp u)) resetFalse) (cont f bank')
                      | true => t2_prependCircuit (s3_liftCircuit (s3_w1 (s3_spareWire n d a_comp u)) resetTrue) subT)).channelRef m_ref σ) =
                ((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) +
                ((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc (subT.channelRef m_ref σ_T) := by
              rw [t2_channelRef_gate, t2_channelRef_measure,
                s3_channelRef_prependCircuit, s3_channelRef_prependCircuit,
                s3_liftCircuit_unitary, s3_liftCircuit_unitary]
              dsimp only [s3_w1]
              rw [hst.1, hst.2, t2_channelRef_smul, t2_channelRef_smul,
                t2_partialTraceAnc_add, t2_partialTraceAnc_smul, t2_partialTraceAnc_smul]
            rw [hch]
            have hsub :
                (((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) +
                  ((1 / 2 : ℝ) : ℂ) • t2_partialTraceAnc (subT.channelRef m_ref σ_T)) - target_mat =
                ((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) +
                ((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc (subT.channelRef m_ref σ_T) - target_mat) := by
              have hhalf : ((1 / 2 : ℝ) : ℂ) • target_mat + ((1 / 2 : ℝ) : ℂ) • target_mat = target_mat := by
                rw [← add_smul]; norm_num
              conv_lhs => rhs; rw [← hhalf]
              simp only [smul_sub]; abel
            have hHermF : (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat).IsHermitian :=
              (t2_isHermitian_partialTraceAnc
                (t2_channelRef_isHermitian _ hσF_dens.1.isHermitian)).sub htarg_dens.1.isHermitian
            have hHermT : (t2_partialTraceAnc (subT.channelRef m_ref σ_T) - target_mat).IsHermitian :=
              (t2_isHermitian_partialTraceAnc
                (t2_channelRef_isHermitian _ hσT_dens.1.isHermitian)).sub htarg_dens.1.isHermitian
            rw [WildeQIT.traceDist, hsub]
            have hadd := t2_traceNorm_add_le
              (t2_isHermitian_real_smul (1 / 2 : ℝ) hHermF)
              (t2_isHermitian_real_smul (1 / 2 : ℝ) hHermT)
            rw [t2_traceNorm_smul_of_nonneg (by norm_num) hHermF,
              t2_traceNorm_smul_of_nonneg (by norm_num) hHermT] at hadd
            calc WildeQIT.traceNorm
                  (((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) +
                    ((1 / 2 : ℝ) : ℂ) • (t2_partialTraceAnc (subT.channelRef m_ref σ_T) - target_mat))
                ≤ (1 / 2 : ℝ) * WildeQIT.traceNorm (t2_partialTraceAnc ((cont f bank').channelRef m_ref σ_F) - target_mat) +
                  (1 / 2 : ℝ) * WildeQIT.traceNorm (t2_partialTraceAnc (subT.channelRef m_ref σ_T) - target_mat) := hadd
              _ ≤ (1 / 2 : ℝ) * s3_binomErr f R + (1 / 2 : ℝ) * s3_binomErr f (R + 1) :=
                  add_le_add (mul_le_mul_of_nonneg_left hdist_F (by norm_num))
                    (mul_le_mul_of_nonneg_left hdist_T (by norm_num))
              _ = s3_binomErr (f + 1) (R + 1) := s3_binomErr_pascal f R
      · have hbf : bank u = false := Bool.eq_false_iff.mpr hbank
        rw [if_neg hbank]
        let bank_mid := Function.update bank u true
        let w4 := s3_w4 n d a_comp (m' + 4) hm target htarg
        let σ₁ := t2_unitConj (embedOp half1.unitary w4) σ
        have hσ₁_dens : WildeQIT.IsDensityOperator σ₁ :=
          t2_isDensityOperator_unitConj
            (t2_embedOp_isUnitary (t2_circuit_unitary_mem_unitary t2_cliffordT_isUnitary half1) w4) hσ
        have hw4_disj_cat : ∀ v : Fin d, v.1 ≤ m' + 3 → s3_catWire n d a_comp v ∉ Set.range w4 := by
          intro v hv hmem
          rcases hmem with ⟨i, hi⟩
          dsimp only [w4, s3_w4] at hi
          fin_cases i
          · change s3_catWire n d a_comp u = s3_catWire n d a_comp v at hi
            rw [s3_catWire_inj] at hi; subst hi; simp [u] at hv
          · change target = s3_catWire n d a_comp v at hi
            exact s3_targ_ne_cat n d a_comp (m' + 4) target v htarg hi
          · change s3_spareWire n d a_comp u = s3_catWire n d a_comp v at hi
            exact s3_catWire_ne_spareWire n d a_comp v u hi.symm
          · change s3_scratchWire n d a_comp u = s3_catWire n d a_comp v at hi
            exact s3_catWire_ne_scratchWire n d a_comp v u hi.symm
        have hw4_disj_spare : ∀ v : Fin d, v.1 ≤ m' + 3 → s3_spareWire n d a_comp v ∉ Set.range w4 := by
          intro v hv hmem
          rcases hmem with ⟨i, hi⟩
          dsimp only [w4, s3_w4] at hi
          fin_cases i
          · change s3_catWire n d a_comp u = s3_spareWire n d a_comp v at hi
            exact s3_catWire_ne_spareWire n d a_comp u v hi
          · change target = s3_spareWire n d a_comp v at hi
            exact s3_targ_ne_spare n d a_comp (m' + 4) target v htarg hi
          · change s3_spareWire n d a_comp u = s3_spareWire n d a_comp v at hi
            rw [s3_spareWire_inj] at hi; subst hi; simp [u] at hv
          · change s3_scratchWire n d a_comp u = s3_spareWire n d a_comp v at hi
            exact s3_spareWire_ne_scratchWire n d a_comp v u hi.symm
        have hw4_disj_scr : ∀ t : Fin d, t.1 ≤ m' + 3 → s3_scratchWire n d a_comp t ∉ Set.range w4 := by
          intro t ht hmem
          rcases hmem with ⟨i, hi⟩
          dsimp only [w4, s3_w4] at hi
          fin_cases i
          · change s3_catWire n d a_comp u = s3_scratchWire n d a_comp t at hi
            exact s3_catWire_ne_scratchWire n d a_comp u t hi
          · change target = s3_scratchWire n d a_comp t at hi
            exact s3_targ_ne_scratch n d a_comp (m' + 4) target t (by omega) htarg hi
          · change s3_spareWire n d a_comp u = s3_scratchWire n d a_comp t at hi
            exact s3_spareWire_ne_scratchWire n d a_comp u t hi
          · change s3_scratchWire n d a_comp u = s3_scratchWire n d a_comp t at hi
            rw [s3_scratchWire_inj] at hi; subst hi; simp [u] at ht
        have hanc₁ : s3_HasAncStateLe n d a_comp (m' + 3) bank_mid σ₁ := by
          have hanc_pre : s3_HasAncStateLe n d a_comp (m' + 3) bank_mid σ := by
            refine ⟨fun v hv => hanc.1 v (by omega), fun v hv => ?_, fun t ht => hanc.2.2 t (by omega)⟩
            have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv
            have heqb : bank_mid v = bank v := Function.update_of_ne hne_vu true bank
            simpa [s3_bankVec, heqb] using hanc.2.1 v (by omega)
          exact s3_HasAncStateLe_unitConj_embedOp half1.unitary w4
            hw4_disj_cat hw4_disj_spare hw4_disj_scr hanc_pre
        let cont' : ℕ → s3_Bank d → AdaptiveCircuit CliffordT (s3_N n d a_comp) :=
          fun iFuel' bank' => t2_prependCircuit (s3_liftCircuit w4 half2) (cont iFuel' bank')
        rw [s3_channelRef_prependCircuit, s3_liftCircuit_unitary]
        refine s3_compileRot_close resetFalse resetTrue half1 half2 hstep hsplit
          n d a_comp m' (by omega) (s3_scratchWire n d a_comp u)
          (s3_ValidTarget_scratch n d a_comp (m' + 3) hm)
          iFuel bank_mid cont' m_ref σ₁ target_mat R hσ₁_dens hanc₁ htarg_dens ?_
        intro f' hf' bank' hagree_mid
        dsimp only [cont']
        rw [s3_channelRef_prependCircuit, s3_liftCircuit_unitary]
        let σ_sync := s3_syncBank n d a_comp m_ref bank' m' (by omega) σ
        have hsync_comm :
            s3_syncBank n d a_comp m_ref bank' m' (by omega) σ₁ =
            t2_unitConj (embedOp half1.unitary w4) σ_sync :=
          s3_syncBank_comm_embedOp half1.unitary w4 bank' m' (by omega)
            (fun v _ hv2 => hw4_disj_spare v hv2) σ
        rw [hsync_comm]
        have hw0 : t2_HasPureWire (w4 0) (resourceVec (s3_θ (m' + 4))) σ_sync := by
          have hp0 : t2_HasPureWire (w4 0) (resourceVec (s3_θ (m' + 4))) σ :=
            hanc.1 u (by simp [u])
          exact s3_syncBank_preserves_other_pure bank' m' (by omega)
            (fun v _ _ => s3_catWire_ne_spareWire n d a_comp u v) _ hp0
        have hw2 : t2_HasPureWire (w4 2) plusVec σ_sync := by
          have hp2 : t2_HasPureWire (w4 2) plusVec σ := by
            have h := hanc.2.1 u (by simp [u])
            dsimp only [s3_bankVec] at h; rw [hbf] at h; exact h
          exact s3_syncBank_preserves_other_pure bank' m' (by omega)
            (fun v _ hv2 => by
              intro h
              change s3_spareWire n d a_comp u = s3_spareWire n d a_comp v at h
              rw [s3_spareWire_inj] at h; subst h; simp [u] at hv2) _ hp2
        have hw3 : t2_HasPureWire (w4 3) (basisVec false) σ_sync := by
          have hp3 : t2_HasPureWire (w4 3) (basisVec false) σ := hanc.2.2 u (by simp [u])
          exact s3_syncBank_preserves_other_pure bank' m' (by omega)
            (fun v _ _ => (s3_spareWire_ne_scratchWire n d a_comp v u).symm) _ hp3
        have hhalv := hsplit (s3_N n d a_comp) m_ref w4 (s3_θ (m' + 4)) σ_sync hw0 hw2 hw3
        have hw3_eq : w4 3 = s3_scratchWire n d a_comp u := rfl
        have hw1_eq : w4 1 = target := rfl
        have hw2_eq : w4 2 = s3_spareWire n d a_comp u := rfl
        rw [s3_two_mul_θ_succ (m' + 3), hw3_eq, hw1_eq, hw2_eq] at hhalv
        rw [hhalv]
        have hsync_top :
            t2_traceAndSetWire (s3_spareWire n d a_comp u) (resourceVec (s3_θ (m' + 4))) σ_sync =
            s3_syncBank n d a_comp m_ref bank' (m' + 1) hm σ := by
          dsimp only [s3_syncBank, σ_sync]
          have hbanku : bank' u = true := by
            have h1 := hagree_mid u (by right; simp [u])
            simpa [bank_mid] using h1
          simpa [u, s3_bankVec, hbanku]
        rw [hsync_top]
        have hagree_outer :
            ∀ v : Fin d, v.1 < 3 ∨ (m' + 1) + 3 < v.1 → bank' v = bank v := by
          intro v hv
          have hne_vu : v ≠ u := by intro h; subst h; simp [u] at hv; omega
          rw [hagree_mid v (by omega)]
          exact Function.update_of_ne hne_vu true bank
        exact hcont f' hf' bank' hagree_outer

private lemma s3_j_sub_three_lt {j D : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D)
    (hn1 : j ≠ 1) (hn2 : j ≠ 2) : (j - 3) + 3 < D + 1 := by
  omega

private noncomputable def s3_compileA
    (resetFalse resetTrue : Circuit CliffordT 1)
    (half1 half2 : Circuit CliffordT 4)
    (n D a_comp : ℕ) (hD : 4 ≤ D) :
    AdaptiveCircuit (truncDyadicGates D) n →
    ℕ → s3_Bank (D + 1) → AdaptiveCircuit CliffordT (s3_N n (D + 1) a_comp)
  | .done, _, _ => .done
  | .measure q next, f, bank =>
      .measure (s3_dataWire n (D + 1) a_comp q) (fun out =>
        s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD (next out) f bank)
  | .gate g next, f, bank =>
      letI := Classical.propDecidable
      if hg : g.gate ∈ CliffordT then
        .gate ⟨g.gate, hg, g.wires.trans (s3_dataWireEmb n (D + 1) a_comp)⟩
          (s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD next f bank)
      else
        have hdy : ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ g.gate = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j)) := by
          rcases g.mem with h | h
          · exact False.elim (hg h)
          · exact h
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        let har : g.gate.arity = 1 := congrArg Gate.arity hj.2.2
        let q : Fin n := g.wires (Fin.cast har.symm 0)
        let dw := s3_dataWire n (D + 1) a_comp q
        if hj1 : j = 1 then
          .gate (app1 gateT t2_gateT_mem dw)
            (.gate (app1 gateT t2_gateT_mem dw)
              (s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD next f bank))
        else if hj2 : j = 2 then
          .gate (app1 gateT t2_gateT_mem dw)
            (s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD next f bank)
        else
          let m := j - 3
          have hm : m + 3 < D + 1 := s3_j_sub_three_lt hj.1 hj.2.1 hj1 hj2
          s3_compileRot resetFalse resetTrue half1 half2 n (D + 1) a_comp m hm dw
            (s3_ValidTarget_dataWire n (D + 1) a_comp (m + 3) q)
            f bank (fun f' bank' =>
              s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD next f' bank')

private theorem s3_compileA_maxGates
    (resetFalse resetTrue : Circuit CliffordT 1)
    (half1 half2 : Circuit CliffordT 4)
    (hrF : resetFalse.size ≤ 1) (hrT : resetTrue.size ≤ 5)
    (hh1 : half1.size ≤ 38) (hh2 : half2.size ≤ 36)
    (n D a_comp : ℕ) (hD : 4 ≤ D) :
    ∀ (A : AdaptiveCircuit (truncDyadicGates D) n) (f : ℕ) (bank : s3_Bank (D + 1)),
      (s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD A f bank).maxGates ≤
        2 * A.maxGates + 75 * s3_pot f bank
  | .done, f, bank => by
      simp [s3_compileA, AdaptiveCircuit.maxGates]
  | .measure q next, f, bank => by
      simp only [s3_compileA, AdaptiveCircuit.maxGates]
      have ihf := s3_compileA_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
        n D a_comp hD (next false) f bank
      have iht := s3_compileA_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
        n D a_comp hD (next true) f bank
      exact max_le (by omega) (by omega)
  | .gate g next, f, bank => by
      dsimp only [s3_compileA, AdaptiveCircuit.maxGates]
      split_ifs with hg hj1 hj2
      · simp only [AdaptiveCircuit.maxGates]
        have ih := s3_compileA_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
          n D a_comp hD next f bank
        omega
      · simp only [AdaptiveCircuit.maxGates]
        have ih := s3_compileA_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
          n D a_comp hD next f bank
        omega
      · simp only [AdaptiveCircuit.maxGates]
        have ih := s3_compileA_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
          n D a_comp hD next f bank
        omega
      · refine le_trans
          (s3_compileRot_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
            n (D + 1) a_comp _ _ _ _ f bank _ (2 * next.maxGates)
            (fun f' b' => s3_compileA_maxGates resetFalse resetTrue half1 half2 hrF hrT hh1 hh2
              n D a_comp hD next f' b')) ?_
        omega

private theorem s3_compileA_close
    (resetFalse resetTrue : Circuit CliffordT 1)
    (half1 half2 : Circuit CliffordT 4)
    (hstep :
      ∀ (N m_ref : ℕ) (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank) (θ : ℝ)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        t2_HasPureWire w_bank (resourceVec θ) σ →
        let w1_bank : Fin 1 ↪ Fin N := ⟨fun _ => w_bank, fun i j _ => Subsingleton.elim i j⟩
        let g_cnot := cnotApp t2_cnot_mem_cliffordT w_targ w_bank hne
        let σ_cnot := t2_unitConj (embedOp g_cnot.gate.mat g_cnot.wires) σ
        let P (b : Bool) := AdaptiveCircuit.proj w_bank b
        t2_unitConj (embedOp resetFalse.unitary w1_bank) (t2_unitConj (P false) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t2_unitConj (t2_rotOnWire θ w_targ) (t2_traceAndSetWire w_bank plusVec σ) ∧
        t2_unitConj (embedOp resetTrue.unitary w1_bank) (t2_unitConj (P true) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t2_unitConj (t2_rotOnWire (-θ) w_targ) (t2_traceAndSetWire w_bank plusVec σ))
    (hsplit :
      ∀ (N m_ref : ℕ) (w : Fin 4 ↪ Fin N) (θ : ℝ)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        t2_HasPureWire (w 0) (resourceVec θ) σ →
        t2_HasPureWire (w 2) plusVec σ →
        t2_HasPureWire (w 3) (basisVec false) σ →
        t2_unitConj (embedOp half2.unitary w)
          (t2_unitConj (t2_rotOnWire (2 * θ) (w 3))
            (t2_unitConj (embedOp half1.unitary w) σ)) =
          t2_unitConj (t2_rotOnWire θ (w 1))
            (t2_traceAndSetWire (w 2) (resourceVec θ) σ))
    (n D a_comp : ℕ) (hD : 4 ≤ D) :
    ∀ (A : AdaptiveCircuit (truncDyadicGates D) n)
      (f : ℕ) (bank : s3_Bank (D + 1)) (m_ref : ℕ)
      (σ : Matrix (Fin m_ref × Qubits (s3_N n (D + 1) a_comp))
        (Fin m_ref × Qubits (s3_N n (D + 1) a_comp)) ℂ),
      WildeQIT.IsDensityOperator σ →
      s3_HasAncStateLe n (D + 1) a_comp D bank σ →
      WildeQIT.traceDist
        (t2_partialTraceAnc
          ((s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD A f bank).channelRef m_ref σ))
        (A.channelRef m_ref (t2_partialTraceAnc σ)) ≤
        s3_binomErr f A.maxGates
  | .done, f, bank, m_ref, σ, _, _ => by
      have hdone :
          t2_partialTraceAnc
            ((s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD .done f bank).channelRef m_ref σ) =
          (.done : AdaptiveCircuit (truncDyadicGates D) n).channelRef m_ref (t2_partialTraceAnc σ) := by
        simp [s3_compileA, AdaptiveCircuit.channelRef, AdaptiveCircuit.krausList]
      rw [hdone, t2_traceDist_self]
      exact s3_binomErr_nonneg f _
  | .gate g next, f, bank, m_ref, σ, hσ, hanc => by
      dsimp only [s3_compileA]
      by_cases hg : g.gate ∈ CliffordT
      · rw [dif_pos hg, t2_channelRef_gate, t2_channelRef_gate]
        let g' : GateApp CliffordT (s3_N n (D + 1) a_comp) :=
          ⟨g.gate, hg, g.wires.trans (s3_dataWireEmb n (D + 1) a_comp)⟩
        let σ' := t2_unitConj (embedOp g'.gate.mat g'.wires) σ
        have hU : embedOp g'.gate.mat g'.wires ∈ Matrix.unitaryGroup (Qubits (s3_N n (D + 1) a_comp)) ℂ :=
          t2_embedOp_isUnitary (t2_cliffordT_isUnitary g.gate hg) g'.wires
        have hσ'_dens : WildeQIT.IsDensityOperator σ' := t2_isDensityOperator_unitConj hU hσ
        have hanc' : s3_HasAncStateLe n (D + 1) a_comp D bank σ' :=
          s3_HasAncStateLe_unitConj_data g.gate.mat g.wires hanc
        have hpt' :
            t2_partialTraceAnc σ' =
            t2_unitConj (embedOp g.gate.mat g.wires) (t2_partialTraceAnc σ) :=
          s3_partialTraceAnc_unitConj_embedOp_data g.gate.mat g.wires σ
        have ih := s3_compileA_close resetFalse resetTrue half1 half2 hstep hsplit
          n D a_comp hD next f bank m_ref σ' hσ'_dens hanc'
        rw [hpt'] at ih
        refine le_trans ih (s3_binomErr_mono_right f ?_)
        simp only [AdaptiveCircuit.maxGates]
        exact Nat.le_add_left next.maxGates 1
      · rw [dif_neg hg]
        have hdy : ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ g.gate = Gate.ofMatrix1 (rot (Real.pi / 2 ^ j)) := by
          rcases g.mem with h | h
          · exact False.elim (hg h)
          · exact h
        let j := Classical.choose hdy
        have hj := Classical.choose_spec hdy
        let har : g.gate.arity = 1 := congrArg Gate.arity hj.2.2
        let q : Fin n := g.wires (Fin.cast har.symm 0)
        let dw := s3_dataWire n (D + 1) a_comp q
        have hg_op : embedOp g.gate.mat g.wires = t2_rotOnWire (s3_θ j) q := by
          rw [t2_embedOp_of_gate_eq hj.2.2 g.wires (s3_w1 q) (fun i => by rw [Fin.eq_zero i]; rfl)]
          rfl
        by_cases hj1 : j = 1
        · rw [dif_pos hj1, t2_channelRef_gate, t2_channelRef_gate, t2_channelRef_gate]
          rw [t2_unitConj_mul]
          let wq : Fin 1 ↪ Fin n := s3_w1 q
          have hT_big : embedOp (app1 gateT t2_gateT_mem dw).gate.mat
              (app1 gateT t2_gateT_mem dw).wires *
              embedOp (app1 gateT t2_gateT_mem dw).gate.mat
              (app1 gateT t2_gateT_mem dw).wires =
              embedOp (Gate.ofMatrix1 (gateT * gateT)).mat
                (wq.trans (s3_dataWireEmb n (D + 1) a_comp)) := by
            have hweq : (app1 gateT t2_gateT_mem dw).wires =
                wq.trans (s3_dataWireEmb n (D + 1) a_comp) := by ext i; rfl
            rw [hweq]
            change embedOp (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
                (wq.trans (s3_dataWireEmb n (D + 1) a_comp)) *
              embedOp (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
                (wq.trans (s3_dataWireEmb n (D + 1) a_comp)) =
              embedOp ((gateT * gateT).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
                (wq.trans (s3_dataWireEmb n (D + 1) a_comp))
            rw [← t2_embedOp_mul, ← t2_submatrix1_mul]
          have hT_small : embedOp g.gate.mat g.wires =
              embedOp (Gate.ofMatrix1 (gateT * gateT)).mat wq := by
            rw [hg_op, hj1]
            dsimp only [t2_rotOnWire, s3_θ, wq, s3_w1, Gate.ofMatrix1]
            rw [t2_rot_pi_div_2]
          let σ' := t2_unitConj (embedOp (Gate.ofMatrix1 (gateT * gateT)).mat
              (wq.trans (s3_dataWireEmb n (D + 1) a_comp))) σ
          have hσ'_dens : WildeQIT.IsDensityOperator σ' :=
            t2_isDensityOperator_unitConj
              (t2_embedOp_isUnitary (t2_ofMatrix1_isUnitary (mul_mem t2_gateT_mem_unitary t2_gateT_mem_unitary)) _) hσ
          have hanc' : s3_HasAncStateLe n (D + 1) a_comp D bank σ' :=
            s3_HasAncStateLe_unitConj_data (Gate.ofMatrix1 (gateT * gateT)).mat wq hanc
          have hpt' : t2_partialTraceAnc σ' = t2_unitConj (embedOp g.gate.mat g.wires) (t2_partialTraceAnc σ) :=
            (s3_partialTraceAnc_unitConj_embedOp_data (Gate.ofMatrix1 (gateT * gateT)).mat wq σ).trans
              (by rw [hT_small])
          rw [hT_big]
          change WildeQIT.traceDist (t2_partialTraceAnc ((s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD next f bank).channelRef m_ref σ'))
            (next.channelRef m_ref (t2_unitConj (embedOp g.gate.mat g.wires) (t2_partialTraceAnc σ))) ≤ _
          rw [← hpt']
          refine le_trans (s3_compileA_close resetFalse resetTrue half1 half2 hstep hsplit
            n D a_comp hD next f bank m_ref σ' hσ'_dens hanc') (s3_binomErr_mono_right f ?_)
          simp only [AdaptiveCircuit.maxGates]; exact Nat.le_add_left next.maxGates 1
        · rw [dif_neg hj1]
          by_cases hj2 : j = 2
          · rw [dif_pos hj2, t2_channelRef_gate, t2_channelRef_gate]
            have hweq : (app1 gateT t2_gateT_mem dw).wires =
                (s3_w1 q).trans (s3_dataWireEmb n (D + 1) a_comp) := by ext i; rfl
            have hT_small : embedOp g.gate.mat g.wires =
                embedOp (Gate.ofMatrix1 gateT).mat (s3_w1 q) := by
              rw [hg_op, hj2]
              dsimp only [t2_rotOnWire, s3_θ, s3_w1, Gate.ofMatrix1]
              rw [t2_rot_pi_div_4]
            let σ' := t2_unitConj (embedOp (Gate.ofMatrix1 gateT).mat
                ((s3_w1 q).trans (s3_dataWireEmb n (D + 1) a_comp))) σ
            have hσ'_dens : WildeQIT.IsDensityOperator σ' :=
              t2_isDensityOperator_unitConj
                (t2_embedOp_isUnitary (t2_ofMatrix1_isUnitary t2_gateT_mem_unitary) _) hσ
            have hanc' : s3_HasAncStateLe n (D + 1) a_comp D bank σ' :=
              s3_HasAncStateLe_unitConj_data (Gate.ofMatrix1 gateT).mat (s3_w1 q) hanc
            have hpt' : t2_partialTraceAnc σ' = t2_unitConj (embedOp g.gate.mat g.wires) (t2_partialTraceAnc σ) :=
              (s3_partialTraceAnc_unitConj_embedOp_data (Gate.ofMatrix1 gateT).mat (s3_w1 q) σ).trans
                (by rw [hT_small])
            change WildeQIT.traceDist (t2_partialTraceAnc ((s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD next f bank).channelRef m_ref
              (t2_unitConj (embedOp (app1 gateT t2_gateT_mem dw).gate.mat (app1 gateT t2_gateT_mem dw).wires) σ)))
              (next.channelRef m_ref (t2_unitConj (embedOp g.gate.mat g.wires) (t2_partialTraceAnc σ))) ≤ _
            rw [show t2_unitConj (embedOp (app1 gateT t2_gateT_mem dw).gate.mat (app1 gateT t2_gateT_mem dw).wires) σ = σ' by
              dsimp only [σ']; rw [hweq]; rfl]
            rw [← hpt']
            refine le_trans (s3_compileA_close resetFalse resetTrue half1 half2 hstep hsplit
              n D a_comp hD next f bank m_ref σ' hσ'_dens hanc') (s3_binomErr_mono_right f ?_)
            simp only [AdaptiveCircuit.maxGates]; exact Nat.le_add_left next.maxGates 1
          · rw [dif_neg hj2]
            let m := j - 3
            have hj3 : 3 ≤ j := by have := hj.1; omega
            have hm : m + 3 < D + 1 := by have := hj.2.1; omega
            have hm_eq : m + 3 = j := by omega
            have hρ_dens : WildeQIT.IsDensityOperator (t2_partialTraceAnc σ) :=
              t2_isDensityOperator_partialTraceAnc hσ
            have htarg_dens : WildeQIT.IsDensityOperator
                ((AdaptiveCircuit.gate g next).channelRef m_ref (t2_partialTraceAnc σ)) :=
              t2_isDensityOperator_channelRef (truncDyadicGates_isUnitary D) (.gate g next) hρ_dens
            have hmax_eq : (AdaptiveCircuit.gate g next).maxGates = next.maxGates + 1 := by
              simp [AdaptiveCircuit.maxGates, add_comm]
            rw [hmax_eq]
            have hanc_m : s3_HasAncStateLe n (D + 1) a_comp (m + 3) bank σ :=
              s3_HasAncStateLe_mono (by omega) hanc
            refine s3_compileRot_close resetFalse resetTrue half1 half2 hstep hsplit
              n (D + 1) a_comp m hm dw (s3_ValidTarget_dataWire n (D + 1) a_comp (m + 3) q)
              f bank _ m_ref σ _ next.maxGates hσ hanc_m htarg_dens ?_
            intro f' _ bank' hagree
            let σ_end := t2_unitConj (t2_rotOnWire (s3_θ (m + 3)) dw)
              (s3_syncBank n (D + 1) a_comp m_ref bank' m hm σ)
            have hσ_end_dens : WildeQIT.IsDensityOperator σ_end :=
              t2_isDensityOperator_unitConj (t2_rotOnWire_isUnitary _ _)
                (s3_syncBank_isDensityOperator bank' m hm hσ)
            have hrot_eq : t2_rotOnWire (s3_θ (m + 3)) dw =
                embedOp (Gate.ofMatrix1 (rot (s3_θ (m + 3)))).mat
                  ((s3_w1 q).trans (s3_dataWireEmb n (D + 1) a_comp)) := by
              dsimp [t2_rotOnWire]; congr 1
            have hrot_q : t2_rotOnWire (s3_θ (m + 3)) q =
                embedOp (Gate.ofMatrix1 (rot (s3_θ (m + 3)))).mat (s3_w1 q) := by
              dsimp [t2_rotOnWire]; congr 1
            have hanc_end : s3_HasAncStateLe n (D + 1) a_comp D bank' σ_end := by
              have hanc_sync := s3_syncBank_preserves_HasAncStateLe bank bank' m hm hagree
                (by simpa using hanc)
              have hdata := s3_HasAncStateLe_unitConj_data (Gate.ofMatrix1 (rot (s3_θ (m + 3)))).mat
                (s3_w1 q) hanc_sync
              dsimp only [σ_end]
              rw [hrot_eq]
              exact hdata
            have hpt_end : t2_partialTraceAnc σ_end =
                t2_unitConj (embedOp g.gate.mat g.wires) (t2_partialTraceAnc σ) := by
              dsimp only [σ_end]
              rw [hrot_eq]
              exact (s3_partialTraceAnc_unitConj_embedOp_data
                  (Gate.ofMatrix1 (rot (s3_θ (m + 3)))).mat (s3_w1 q) _).trans
                (by rw [← hrot_q, s3_syncBank_partialTraceAnc bank' m hm σ, hm_eq, hg_op])
            have hch_eq :
                (AdaptiveCircuit.gate g next).channelRef m_ref (t2_partialTraceAnc σ) =
                next.channelRef m_ref (t2_partialTraceAnc σ_end) := by
              rw [t2_channelRef_gate, hpt_end]
            rw [hch_eq]
            exact s3_compileA_close resetFalse resetTrue half1 half2 hstep hsplit
              n D a_comp hD next f' bank' m_ref σ_end hσ_end_dens hanc_end
  | .measure q next, f, bank, m_ref, σ, hσ, hanc => by
      dsimp only [s3_compileA]
      rw [t2_channelRef_measure, t2_channelRef_measure]
      rcases t2_proj_decomp_density (s3_dataWire n (D + 1) a_comp q) hσ with
        ⟨pf, pt, σf, σt, hpf0, hpt0, hpft, hσf, hσt, hdecf, hdect⟩
      change t2_unitConj (AdaptiveCircuit.proj (s3_dataWire n (D + 1) a_comp q) false) σ = (pf : ℂ) • σf at hdecf
      change t2_unitConj (AdaptiveCircuit.proj (s3_dataWire n (D + 1) a_comp q) true) σ = (pt : ℂ) • σt at hdect
      rw [hdecf, hdect, t2_channelRef_smul, t2_channelRef_smul,
        t2_partialTraceAnc_add, t2_partialTraceAnc_smul, t2_partialTraceAnc_smul]
      have hptf :
          t2_unitConj (AdaptiveCircuit.proj q false) (t2_partialTraceAnc σ) =
          (pf : ℂ) • t2_partialTraceAnc σf := by
        rw [← s3_partialTraceAnc_unitConj_proj_data q false σ]
        change t2_partialTraceAnc (t2_unitConj (AdaptiveCircuit.proj (s3_dataWire n (D + 1) a_comp q) false) σ) = _
        rw [hdecf, t2_partialTraceAnc_smul]
      have hptt :
          t2_unitConj (AdaptiveCircuit.proj q true) (t2_partialTraceAnc σ) =
          (pt : ℂ) • t2_partialTraceAnc σt := by
        rw [← s3_partialTraceAnc_unitConj_proj_data q true σ]
        change t2_partialTraceAnc (t2_unitConj (AdaptiveCircuit.proj (s3_dataWire n (D + 1) a_comp q) true) σ) = _
        rw [hdect, t2_partialTraceAnc_smul]
      rw [hptf, hptt, t2_channelRef_smul, t2_channelRef_smul]
      let cf := s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD (next false) f bank
      let ct := s3_compileA resetFalse resetTrue half1 half2 n D a_comp hD (next true) f bank
      have hsub :
          (((pf : ℂ) • t2_partialTraceAnc (cf.channelRef m_ref σf) +
            (pt : ℂ) • t2_partialTraceAnc (ct.channelRef m_ref σt)) -
           ((pf : ℂ) • (next false).channelRef m_ref (t2_partialTraceAnc σf) +
            (pt : ℂ) • (next true).channelRef m_ref (t2_partialTraceAnc σt))) =
          (pf : ℂ) • (t2_partialTraceAnc (cf.channelRef m_ref σf) -
            (next false).channelRef m_ref (t2_partialTraceAnc σf)) +
          (pt : ℂ) • (t2_partialTraceAnc (ct.channelRef m_ref σt) -
            (next true).channelRef m_ref (t2_partialTraceAnc σt)) := by
        simp only [smul_sub]; abel
      have hHermf :
          (t2_partialTraceAnc (cf.channelRef m_ref σf) -
            (next false).channelRef m_ref (t2_partialTraceAnc σf)).IsHermitian :=
        (t2_isHermitian_partialTraceAnc (t2_channelRef_isHermitian _ hσf.1.isHermitian)).sub
          (t2_channelRef_isHermitian _ (t2_isDensityOperator_partialTraceAnc hσf).1.isHermitian)
      have hHermt :
          (t2_partialTraceAnc (ct.channelRef m_ref σt) -
            (next true).channelRef m_ref (t2_partialTraceAnc σt)).IsHermitian :=
        (t2_isHermitian_partialTraceAnc (t2_channelRef_isHermitian _ hσt.1.isHermitian)).sub
          (t2_channelRef_isHermitian _ (t2_isDensityOperator_partialTraceAnc hσt).1.isHermitian)
      have htermf :
          pf * WildeQIT.traceNorm
            (t2_partialTraceAnc (cf.channelRef m_ref σf) -
              (next false).channelRef m_ref (t2_partialTraceAnc σf)) ≤
          pf * s3_binomErr f (AdaptiveCircuit.measure q next).maxGates := by
        by_cases hpf_zero : pf = 0
        · rw [hpf_zero]; simp
        · have hancf := s3_HasAncStateLe_of_proj_smul q false hpf_zero hanc hdecf
          have ihf := s3_compileA_close resetFalse resetTrue half1 half2 hstep hsplit
            n D a_comp hD (next false) f bank m_ref σf hσf hancf
          have hmono := s3_binomErr_mono_right f
            (le_max_left (next false).maxGates (next true).maxGates)
          exact mul_le_mul_of_nonneg_left (le_trans ihf hmono) hpf0
      have htermt :
          pt * WildeQIT.traceNorm
            (t2_partialTraceAnc (ct.channelRef m_ref σt) -
              (next true).channelRef m_ref (t2_partialTraceAnc σt)) ≤
          pt * s3_binomErr f (AdaptiveCircuit.measure q next).maxGates := by
        by_cases hpt_zero : pt = 0
        · rw [hpt_zero]; simp
        · have hanct := s3_HasAncStateLe_of_proj_smul q true hpt_zero hanc hdect
          have iht := s3_compileA_close resetFalse resetTrue half1 half2 hstep hsplit
            n D a_comp hD (next true) f bank m_ref σt hσt hanct
          have hmono := s3_binomErr_mono_right f
            (le_max_right (next false).maxGates (next true).maxGates)
          exact mul_le_mul_of_nonneg_left (le_trans iht hmono) hpt0
      rw [WildeQIT.traceDist, hsub]
      have hadd := t2_traceNorm_add_le
        (t2_isHermitian_real_smul pf hHermf) (t2_isHermitian_real_smul pt hHermt)
      rw [t2_traceNorm_smul_of_nonneg hpf0 hHermf, t2_traceNorm_smul_of_nonneg hpt0 hHermt] at hadd
      calc WildeQIT.traceNorm
            ((pf : ℂ) • (t2_partialTraceAnc (cf.channelRef m_ref σf) -
                (next false).channelRef m_ref (t2_partialTraceAnc σf)) +
              (pt : ℂ) • (t2_partialTraceAnc (ct.channelRef m_ref σt) -
                (next true).channelRef m_ref (t2_partialTraceAnc σt)))
          ≤ pf * WildeQIT.traceNorm
              (t2_partialTraceAnc (cf.channelRef m_ref σf) -
                (next false).channelRef m_ref (t2_partialTraceAnc σf)) +
            pt * WildeQIT.traceNorm
              (t2_partialTraceAnc (ct.channelRef m_ref σt) -
                (next true).channelRef m_ref (t2_partialTraceAnc σt)) := hadd
        _ ≤ pf * s3_binomErr f (AdaptiveCircuit.measure q next).maxGates +
            pt * s3_binomErr f (AdaptiveCircuit.measure q next).maxGates :=
            add_le_add htermf htermt
        _ = (pf + pt) * s3_binomErr f (AdaptiveCircuit.measure q next).maxGates := by ring
        _ = s3_binomErr f (AdaptiveCircuit.measure q next).maxGates := by rw [hpft, one_mul]

/-! ### Part 6: Quantitative Bounds and Final Assembly -/

private lemma t2_log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma t2_real_pow_ge_of_ceil_div_log2 (x : ℝ) (hx : 1 ≤ x) :
    x ≤ (2 : ℝ) ^ (Nat.ceil (Real.log x / Real.log 2)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hdiv_nonneg : 0 ≤ Real.log x / Real.log 2 := div_nonneg hlogx_nonneg hlog2_pos.le
  have hceil_ge : Real.log x / Real.log 2 ≤ (Nat.ceil (Real.log x / Real.log 2) : ℝ) :=
    Nat.le_ceil _
  have hrpow : (2 : ℝ) ^ (Real.log x / Real.log 2) ≤
      (2 : ℝ) ^ (Nat.ceil (Real.log x / Real.log 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil_ge
  have h_eq : (2 : ℝ) ^ (Real.log x / Real.log 2) = x := by
    rw [← Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (by linarith)]
    rfl
  rw [h_eq, Real.rpow_natCast] at hrpow
  exact hrpow

private lemma t2_log2Gε_le (G : ℕ) (hG : 1 ≤ G) (ε : ℝ) (hε0 : 0 < ε) :
    Real.log (2 * (G : ℝ) / ε) ≤ 2 * (G : ℝ) + Real.log (1 / ε) := by
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hsplit_log : Real.log (2 * (G : ℝ) / ε) =
      Real.log 2 + Real.log (G : ℝ) + Real.log (1 / ε) := by
    rw [show 2 * (G : ℝ) / ε = 2 * (G : ℝ) * (1 / ε) by ring,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith)]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlogG_le : Real.log (G : ℝ) ≤ (G : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (G : ℝ))]
  linarith

private lemma t2_d_le_log (G : ℕ) (hG : 1 ≤ G) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) + 4 + 1 : ℕ) : ℝ) ≤
      28 * Real.log (2 * (G : ℝ) / ε) := by
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have h2Gε_ge2 : (2 : ℝ) ≤ 2 * (G : ℝ) / ε :=
    (le_div_iff₀ hε0).mpr (by nlinarith)
  have hlog2Gε_ge : (1 / 2 : ℝ) < Real.log (2 * (G : ℝ) / ε) := by
    have h1 : Real.log 2 ≤ Real.log (2 * (G : ℝ) / ε) :=
      Real.log_le_log (by norm_num) h2Gε_ge2
    linarith [t2_log_two_gt_half]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h64pi_ge : (64 : ℝ) ≤ 64 * Real.pi * (G : ℝ) / ε := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact (le_div_iff₀ hε0).mpr (by nlinarith)
  have hceil_lt : (Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) : ℝ) ≤
      Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2 + 1 := by
    refine (Nat.ceil_lt_add_one ?_).le
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have hlog64 : Real.log (64 * Real.pi * (G : ℝ) / ε) ≤
      7 * Real.log 2 + Real.log (2 * (G : ℝ) / ε) := by
    have h1 : 64 * Real.pi * (G : ℝ) / ε ≤ 128 * (2 * (G : ℝ) / ε) := by
      have hpi4 : Real.pi < 4 := Real.pi_lt_four
      have hGε : 0 ≤ (G : ℝ) / ε := by positivity
      have hlhs : 64 * Real.pi * (G : ℝ) / ε = (64 * Real.pi) * ((G : ℝ) / ε) := by ring
      have hrhs : 128 * (2 * (G : ℝ) / ε) = 256 * ((G : ℝ) / ε) := by ring
      rw [hlhs, hrhs]
      exact mul_le_mul_of_nonneg_right (by linarith) hGε
    have h2 : Real.log (64 * Real.pi * (G : ℝ) / ε) ≤ Real.log (128 * (2 * (G : ℝ) / ε)) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log (128 * (2 * (G : ℝ) / ε)) =
        Real.log ((2 : ℝ) ^ 7) + Real.log (2 * (G : ℝ) / ε) := by
      rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num]
      exact Real.log_mul (by positivity) (by linarith)
    rw [h3, Real.log_pow] at h2
    push_cast at h2
    exact h2
  have hdiv_le : Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2 ≤
      7 + 2 * Real.log (2 * (G : ℝ) / ε) := by
    rw [div_le_iff₀ hlog2_pos]
    have hmul : (7 + 2 * Real.log (2 * (G : ℝ) / ε)) * Real.log 2 =
        7 * Real.log 2 + Real.log (2 * (G : ℝ) / ε) * (2 * Real.log 2) := by ring
    rw [hmul]
    have h2log2 : 1 ≤ 2 * Real.log 2 := by linarith [t2_log_two_gt_half]
    have hnonneg : 0 ≤ Real.log (2 * (G : ℝ) / ε) := by linarith
    nlinarith
  have hd_cast : ((Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) + 4 + 1 : ℕ) : ℝ) =
      (Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) : ℝ) + 5 := by
    push_cast; ring
  linarith

private lemma t2_m_cut_le (G : ℕ) (hG : 1 ≤ G) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ((max (4 * G) (Nat.ceil (8 * Real.log (8 / ε))) : ℕ) : ℝ) ≤
      29 * ((G : ℝ) + Real.log (1 / ε)) := by
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have hlog_1ε_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hm_nat : max (4 * G) (Nat.ceil (8 * Real.log (8 / ε))) ≤
      4 * G + Nat.ceil (8 * Real.log (8 / ε)) := by omega
  have hm_real : ((max (4 * G) (Nat.ceil (8 * Real.log (8 / ε))) : ℕ) : ℝ) ≤
      4 * (G : ℝ) + (Nat.ceil (8 * Real.log (8 / ε)) : ℝ) := by
    exact_mod_cast hm_nat
  have h8ε_ge1 : 1 ≤ 8 / ε := by rw [one_le_div hε0]; linarith
  have h8log_nonneg : 0 ≤ 8 * Real.log (8 / ε) :=
    mul_nonneg (by norm_num) (Real.log_nonneg h8ε_ge1)
  have hceil_ub : (Nat.ceil (8 * Real.log (8 / ε)) : ℝ) ≤ 8 * Real.log (8 / ε) + 1 :=
    (Nat.ceil_lt_add_one h8log_nonneg).le
  have hlog8ε : Real.log (8 / ε) ≤ 3 + Real.log (1 / ε) := by
    rw [show 8 / ε = 8 * (1 / ε) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog8_le : Real.log ((2 : ℝ) ^ 3) ≤ 3 := by
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h8eq : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [← h8eq] at hlog8_le
    linarith
  linarith

end Theorem2AncillaBoundProof

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n G : ℕ), 1 ≤ G → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ A : AdaptiveCircuit dyadicGates n, A.maxGates ≤ G →
        ∃ (a : ℕ) (B : AdaptiveCircuit CliffordT (n + a)),
          (B.maxGates : ℝ) ≤ C * ((G : ℝ) + Real.log (1 / ε)) ∧
          (a : ℝ) ≤ C * Real.log (2 * (G : ℝ) / ε) ∧
          DiamondClose B.dataChannelRef A.channelRef ε := by
  obtain ⟨C₃, h3⟩ := ConstOverheadCompile.Main.Supplement.theorem_3
  let C₃' : ℝ := max C₃ 1
  obtain ⟨hC₃'_ge1, h3_comp⟩ := Theorem2AncillaBoundProof.compress_theorem_3 C₃ h3
  let C : ℝ := max ((3 + 4 * C₃') * 28) (112 * C₃' + 4352)
  have hC_pos : 0 < C := by
    have : 0 < (3 + 4 * C₃') * 28 := by linarith only [hC₃'_ge1]
    exact lt_of_lt_of_le this (le_max_left _ _)
  refine ⟨C, hC_pos, fun n G hG ε hε0 hε1 A hAG => ?_⟩
  have hG_real : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
  have h2Gε_ge2 : (2 : ℝ) ≤ 2 * (G : ℝ) / ε := by
    have h1 : 2 * (1 : ℝ) ≤ 2 * (G : ℝ) := by linarith only [hG_real]
    exact (le_div_iff₀ hε0).mpr (by nlinarith only [h1, hε1])
  have hlog2Gε_ge : (1 / 2 : ℝ) < Real.log (2 * (G : ℝ) / ε) := by
    have h1 : Real.log 2 ≤ Real.log (2 * (G : ℝ) / ε) := Real.log_le_log (by norm_num) h2Gε_ge2
    linarith only [h1, Theorem2AncillaBoundProof.t2_log_two_gt_half]
  have h64pi_ge : (64 : ℝ) ≤ 64 * Real.pi * (G : ℝ) / ε := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have h1 : 64 * ε ≤ 64 * Real.pi * (G : ℝ) := by nlinarith only [hpi, hG_real, hε1]
    exact (le_div_iff₀ hε0).mpr h1
  let D : ℕ := Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) + 4
  have hD_ge4 : 4 ≤ D := by omega
  let d : ℕ := D + 1
  have hd_ge1 : 1 ≤ d := by omega
  have h2D_ge : 64 * Real.pi * (G : ℝ) / ε ≤ (2 : ℝ) ^ D := by
    have h1 := Theorem2AncillaBoundProof.t2_real_pow_ge_of_ceil_div_log2
      (64 * Real.pi * (G : ℝ) / ε) (by linarith only [h64pi_ge])
    have hpow : (2 : ℝ) ^ Nat.ceil (Real.log (64 * Real.pi * (G : ℝ) / ε) / Real.log 2) ≤
        (2 : ℝ) ^ D :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_trans h1 hpow
  have hD_pi_bound : Real.pi / (2 : ℝ) ^ D ≤ ε / (4 * (G : ℝ)) := by
    have h2D_pos : (0 : ℝ) < (2 : ℝ) ^ D := by positivity
    have h1 : 64 * Real.pi * (G : ℝ) ≤ (2 : ℝ) ^ D * ε := (div_le_iff₀ hε0).mp h2D_ge
    rw [div_le_div_iff₀ h2D_pos (by positivity)]
    have hprod : 0 ≤ Real.pi * (G : ℝ) := by positivity
    linarith only [h1, hprod]
  have hD_prep_bound : 4 * ((1 : ℝ) / 2) ^ d ≤ ε / 4 := by
    have h1 : 4 * ((1 : ℝ) / 2) ^ d = 2 / (2 : ℝ) ^ D := by
      dsimp only [d]
      rw [pow_succ, div_pow, one_pow]
      field_simp
      ring
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2D_ge_8 : 8 / ε ≤ (2 : ℝ) ^ D := by
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hnum : 8 ≤ 64 * Real.pi * (G : ℝ) := by nlinarith only [hpi, hG_real]
      exact le_trans (div_le_div_of_nonneg_right hnum hε0.le) h2D_ge
    have h2 : 8 ≤ (2 : ℝ) ^ D * ε := (div_le_iff₀ hε0).mp h2D_ge_8
    linarith only [h2]
  have hd_le_log : (d : ℝ) ≤ 28 * Real.log (2 * (G : ℝ) / ε) :=
    Theorem2AncillaBoundProof.t2_d_le_log G hG ε hε0 hε1
  -- Step A: Truncate A
  let A_trunc := Theorem2AncillaBoundProof.truncA D A
  have hA_trunc_max : A_trunc.maxGates ≤ G :=
    le_trans (Theorem2AncillaBoundProof.truncA_maxGates D A) hAG
  have hA_trunc_close : ∀ m_ref ρ, WildeQIT.IsDensityOperator ρ →
      WildeQIT.traceDist (A_trunc.channelRef m_ref ρ) (A.channelRef m_ref ρ) ≤ ε / 4 := by
    intro m_ref ρ hρ
    have h1 := Theorem2AncillaBoundProof.truncA_close D (by positivity) hD_pi_bound A m_ref ρ hρ
    have h2 : (A.maxGates : ℝ) * (ε / (4 * (G : ℝ))) ≤ (G : ℝ) * (ε / (4 * (G : ℝ))) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hAG) (by positivity)
    have h3' : (G : ℝ) * (ε / (4 * (G : ℝ))) = ε / 4 := by field_simp
    linarith only [h1, h2, h3']
  -- Step B: Compress theorem_3
  obtain ⟨a_comp, U_comp, φ, hU_size, ha_comp_le, hU_err⟩ := h3_comp d hd_ge1
  let a_copy := d + a_comp
  let a := a_copy + (a_copy + d)
  let cPrep := Theorem2AncillaBoundProof.s3_cPrep U_comp
  obtain ⟨hPrep_norm, hPrep_close⟩ :=
    Theorem2AncillaBoundProof.s3_cPrep_mulVec_and_close U_comp φ hU_err
  -- Step C: Compile A_trunc
  obtain ⟨resetFalse, resetTrue, hrF, hrT, hstep⟩ := Theorem2AncillaBoundProof.t2_stateInjection_step
  obtain ⟨half1, half2, hh1, hh2, hsplit⟩ := Theorem2AncillaBoundProof.t2_phaseHalving_split
  let m_cut : ℕ := max (4 * G) (Nat.ceil (8 * Real.log (8 / ε)))
  let bank₀ : Theorem2AncillaBoundProof.s3_Bank d := fun _ => true
  let B_circ := Theorem2AncillaBoundProof.s3_compileA resetFalse resetTrue half1 half2
    n D a_comp hD_ge4 A_trunc m_cut bank₀
  let B := Theorem2AncillaBoundProof.t2_prependCircuit
    (Theorem2AncillaBoundProof.t2_liftAncCircuit n cPrep) B_circ
  refine ⟨a, B, ?_, ?_, ?_⟩
  · -- Gate count bound
    have hmax : (B.maxGates : ℝ) = (cPrep.size : ℝ) + (B_circ.maxGates : ℝ) := by
      dsimp only [B]
      rw [Theorem2AncillaBoundProof.t2_prependCircuit_maxGates,
        Theorem2AncillaBoundProof.t2_liftAncCircuit_size]
      push_cast; ring
    have hcPrep_sz : (cPrep.size : ℝ) ≤ 2 * C₃' * (d : ℝ) := by
      have h1 : cPrep.size = 2 * U_comp.size := Theorem2AncillaBoundProof.s3_cPrep_size U_comp
      have h2 : (cPrep.size : ℝ) = 2 * (U_comp.size : ℝ) := by exact_mod_cast h1
      rw [h2]; linarith only [hU_size]
    have hB_circ_max : (B_circ.maxGates : ℝ) ≤ 2 * (G : ℝ) + 150 * (m_cut : ℝ) := by
      have hemp : Theorem2AncillaBoundProof.s3_emptyCount bank₀ = 0 := by
        simp [Theorem2AncillaBoundProof.s3_emptyCount, bank₀]
      have hpot0 : Theorem2AncillaBoundProof.s3_pot m_cut bank₀ = 2 * m_cut := by
        simp [Theorem2AncillaBoundProof.s3_pot, hemp]
      have h1 := Theorem2AncillaBoundProof.s3_compileA_maxGates resetFalse resetTrue half1 half2
        hrF hrT hh1 hh2 n D a_comp hD_ge4 A_trunc m_cut bank₀
      rw [hpot0] at h1
      have hnat : B_circ.maxGates ≤ 2 * G + 150 * m_cut := by
        dsimp only [B_circ]; omega
      exact_mod_cast hnat
    have hlog_1ε_nonneg : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
    have hlog2Gε_le : Real.log (2 * (G : ℝ) / ε) ≤ 2 * (G : ℝ) + Real.log (1 / ε) :=
      Theorem2AncillaBoundProof.t2_log2Gε_le G hG ε hε0
    have hm_cut_le : (m_cut : ℝ) ≤ 29 * ((G : ℝ) + Real.log (1 / ε)) :=
      Theorem2AncillaBoundProof.t2_m_cut_le G hG ε hε0 hε1
    have hd_sum : (d : ℝ) ≤ 56 * ((G : ℝ) + Real.log (1 / ε)) := by
      linarith only [hd_le_log, hlog2Gε_le, hlog_1ε_nonneg]
    have htotal : (B.maxGates : ℝ) ≤ (112 * C₃' + 4352) * ((G : ℝ) + Real.log (1 / ε)) := by
      rw [hmax]
      have h1 : 2 * C₃' * (d : ℝ) ≤ 2 * C₃' * (56 * ((G : ℝ) + Real.log (1 / ε))) :=
        mul_le_mul_of_nonneg_left hd_sum (by linarith only [hC₃'_ge1])
      linarith only [hcPrep_sz, hB_circ_max, hm_cut_le, h1, hlog_1ε_nonneg]
    have hC_ge : 112 * C₃' + 4352 ≤ C := le_max_right _ _
    exact le_trans htotal (mul_le_mul_of_nonneg_right hC_ge (by linarith only [hG_real, hlog_1ε_nonneg]))
  · -- Ancilla bound
    have ha_eq : (a : ℝ) = 3 * (d : ℝ) + 2 * (a_comp : ℝ) := by
      dsimp only [a, a_copy]; push_cast; ring
    have ha_comp_real : (a_comp : ℝ) ≤ 2 * C₃' * (d : ℝ) := by
      have h1 : (a_comp : ℝ) ≤ 2 * (U_comp.size : ℝ) := by exact_mod_cast ha_comp_le
      linarith only [h1, hU_size]
    have ha_le : (a : ℝ) ≤ (3 + 4 * C₃') * (d : ℝ) := by
      linarith only [ha_eq, ha_comp_real]
    have ha_log : (a : ℝ) ≤ (3 + 4 * C₃') * 28 * Real.log (2 * (G : ℝ) / ε) := by
      have hnonneg : 0 ≤ 3 + 4 * C₃' := by linarith only [hC₃'_ge1]
      calc (a : ℝ) ≤ (3 + 4 * C₃') * (d : ℝ) := ha_le
        _ ≤ (3 + 4 * C₃') * (28 * Real.log (2 * (G : ℝ) / ε)) :=
            mul_le_mul_of_nonneg_left hd_le_log hnonneg
        _ = (3 + 4 * C₃') * 28 * Real.log (2 * (G : ℝ) / ε) := by ring
    have hC_ge : (3 + 4 * C₃') * 28 ≤ C := le_max_left _ _
    exact le_trans ha_log (mul_le_mul_of_nonneg_right hC_ge (by linarith only [hlog2Gε_ge]))
  · -- Diamond distance bound
    intro m_ref ρ hρ
    dsimp only [B]
    rw [Theorem2AncillaBoundProof.t2_prependAnc_dataChannelRef]
    have hgrad_norm := Theorem2AncillaBoundProof.s3_norm_sq_gradBankVec d a_comp
    have h1 : WildeQIT.traceDist
        (Theorem2AncillaBoundProof.t2_partialTraceAnc (B_circ.channelRef m_ref
          (Theorem2AncillaBoundProof.t2_tensorAncVec (cPrep.unitary.mulVec
            (Theorem2AncillaBoundProof.t2_ket0Anc a)) ρ)))
        (Theorem2AncillaBoundProof.t2_partialTraceAnc (B_circ.channelRef m_ref
          (Theorem2AncillaBoundProof.t2_tensorAncVec
            (Theorem2AncillaBoundProof.s3_gradBankVec d a_comp) ρ))) ≤ ε / 4 := by
      have hcast : (((-2 * φ : ℝ) : ℂ)) = (-2 * φ : ℂ) := by push_cast; rfl
      have hPrep_close' : Real.sqrt (∑ z : Qubits a,
          ‖Complex.exp (((-2 * φ : ℝ) : ℂ) * Complex.I) *
            (cPrep.unitary.mulVec (Theorem2AncillaBoundProof.t2_ket0Anc a)) z -
            Theorem2AncillaBoundProof.s3_gradBankVec d a_comp z‖ ^ 2) ≤
          2 * ((1 : ℝ) / 2) ^ d := by
        simpa only [hcast] using hPrep_close
      have happrox := Theorem2AncillaBoundProof.t2_channelWithAnc_approx_le
        Theorem2AncillaBoundProof.t2_cliffordT_isUnitary B_circ hPrep_norm hgrad_norm
        (by positivity) (-2 * φ) hPrep_close' m_ref hρ
      linarith only [happrox, hD_prep_bound]
    have hσ_dens : WildeQIT.IsDensityOperator
        (Theorem2AncillaBoundProof.t2_tensorAncVec
          (Theorem2AncillaBoundProof.s3_gradBankVec d a_comp) ρ) :=
      Theorem2AncillaBoundProof.t2_isDensityOperator_tensorAncVec hgrad_norm hρ
    have hanc₀ : Theorem2AncillaBoundProof.s3_HasAncStateLe n (D + 1) a_comp D bank₀
        (Theorem2AncillaBoundProof.t2_tensorAncVec
          (Theorem2AncillaBoundProof.s3_gradBankVec d a_comp) ρ) :=
      Theorem2AncillaBoundProof.s3_HasAncStateLe_init n d a_comp ρ
    have h2_raw := Theorem2AncillaBoundProof.s3_compileA_close resetFalse resetTrue half1 half2
      hstep hsplit n D a_comp hD_ge4 A_trunc m_cut bank₀ m_ref
      (Theorem2AncillaBoundProof.t2_tensorAncVec
        (Theorem2AncillaBoundProof.s3_gradBankVec d a_comp) ρ)
      hσ_dens hanc₀
    rw [Theorem2AncillaBoundProof.s3_partialTraceAnc_tensorAncVec hgrad_norm ρ] at h2_raw
    change WildeQIT.traceDist
      (Theorem2AncillaBoundProof.t2_partialTraceAnc (B_circ.channelRef m_ref
        (Theorem2AncillaBoundProof.t2_tensorAncVec
          (Theorem2AncillaBoundProof.s3_gradBankVec d a_comp) ρ)))
      (A_trunc.channelRef m_ref ρ) ≤
      Theorem2AncillaBoundProof.s3_binomErr m_cut A_trunc.maxGates at h2_raw
    have h2 : WildeQIT.traceDist
        (Theorem2AncillaBoundProof.t2_partialTraceAnc (B_circ.channelRef m_ref
          (Theorem2AncillaBoundProof.t2_tensorAncVec
            (Theorem2AncillaBoundProof.s3_gradBankVec d a_comp) ρ)))
        (A_trunc.channelRef m_ref ρ) ≤ ε / 4 := by
      have hmono := Theorem2AncillaBoundProof.s3_binomErr_mono_right m_cut hA_trunc_max
      have h4G : 4 * G ≤ m_cut := le_max_left _ _
      have hbin := ConstOverheadCompile.Main.binomial_tail_eq16 G m_cut h4G
      have hceil_le : Nat.ceil (8 * Real.log (8 / ε)) ≤ m_cut := le_max_right _ _
      have hm_ge : 8 * Real.log (8 / ε) ≤ (m_cut : ℝ) := by
        have h1' : 8 * Real.log (8 / ε) ≤ (Nat.ceil (8 * Real.log (8 / ε)) : ℝ) := Nat.le_ceil _
        have h2' : ((Nat.ceil (8 * Real.log (8 / ε)) : ℕ) : ℝ) ≤ (m_cut : ℝ) := by exact_mod_cast hceil_le
        linarith only [h1', h2']
      have hexp_le : Real.exp (-(m_cut : ℝ) / 8) ≤ ε / 8 := by
        have hneg : -(m_cut : ℝ) / 8 ≤ -Real.log (8 / ε) := by linarith only [hm_ge]
        have hexp_mono := Real.exp_le_exp.mpr hneg
        have h8ε_pos : 0 < 8 / ε := by positivity
        have hexp_eq : Real.exp (-Real.log (8 / ε)) = ε / 8 := by
          rw [Real.exp_neg, Real.exp_log h8ε_pos, inv_div]
        linarith only [hexp_mono, hexp_eq]
      dsimp only [Theorem2AncillaBoundProof.s3_binomErr] at h2_raw hmono
      linarith only [h2_raw, hmono, hbin, hexp_le]
    have h3' := hA_trunc_close m_ref ρ hρ
    have hHerm1 : (Theorem2AncillaBoundProof.t2_partialTraceAnc (B_circ.channelRef m_ref
        (Theorem2AncillaBoundProof.t2_tensorAncVec (cPrep.unitary.mulVec
          (Theorem2AncillaBoundProof.t2_ket0Anc a)) ρ))).IsHermitian :=
      Theorem2AncillaBoundProof.t2_isHermitian_partialTraceAnc
        (Theorem2AncillaBoundProof.t2_channelRef_isHermitian B_circ
          (Theorem2AncillaBoundProof.t2_isDensityOperator_tensorAncVec hPrep_norm hρ).1.isHermitian)
    have hHerm2 : (Theorem2AncillaBoundProof.t2_partialTraceAnc (B_circ.channelRef m_ref
        (Theorem2AncillaBoundProof.t2_tensorAncVec
          (Theorem2AncillaBoundProof.s3_gradBankVec d a_comp) ρ))).IsHermitian :=
      Theorem2AncillaBoundProof.t2_isHermitian_partialTraceAnc
        (Theorem2AncillaBoundProof.t2_channelRef_isHermitian B_circ hσ_dens.1.isHermitian)
    have hHerm3 : (A_trunc.channelRef m_ref ρ).IsHermitian :=
      Theorem2AncillaBoundProof.t2_channelRef_isHermitian A_trunc hρ.1.isHermitian
    have hHerm4 : (A.channelRef m_ref ρ).IsHermitian :=
      Theorem2AncillaBoundProof.t2_channelRef_isHermitian A hρ.1.isHermitian
    have htri1 := Theorem2AncillaBoundProof.t2_traceDist_triangle hHerm1 hHerm2 hHerm3
    have htri2 := Theorem2AncillaBoundProof.t2_traceDist_triangle hHerm1 hHerm3 hHerm4
    linarith only [h1, h2, h3', htri1, htri2, hε0]
