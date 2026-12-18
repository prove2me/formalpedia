-- Prove2me | solution 1 for DepthOptQC.Synth.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:17:14.484505+00:00
-- url     : https://prove2.me/submissions/d478193a-d56f-4ee9-a3f7-6aa748a6e2dd

import Definitions.hex_02.hex_60.Def_DepthOptQC_Synth_LayeredCircuit
import Definitions.hex_b1.hex_e0.Def_DepthOptQC_Synth_CleanlyApprox
import Definitions.hex_3f.hex_39.Def_DepthOptQC_Synth_rzQ

open DepthOptQC.Synth
open QAlgorithms
open Matrix
open scoped Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace L6

/-! ## Embedded gates are unitary -/

/-- splitting a register into the wires of an embedding and the remaining wires -/
noncomputable def splitEquiv {k n : ℕ} (w : Fin k ↪ Fin n) :
    Qubits n ≃ Qubits k × ({i : Fin n // i ∉ Set.range w} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range w) (fun _ => Bool)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective w w.injective).symm (Equiv.refl Bool))
      (Equiv.refl _))

theorem splitEquiv_fst {k n : ℕ} (w : Fin k ↪ Fin n) (z : Qubits n) :
    (splitEquiv w z).1 = z ∘ w := by
  funext j
  simp [splitEquiv, Equiv.arrowCongr_apply, Equiv.piEquivPiSubtypeProd]

theorem splitEquiv_snd {k n : ℕ} (w : Fin k ↪ Fin n) (z : Qubits n) :
    (splitEquiv w z).2 = fun i => z i.1 := by
  funext j
  simp [splitEquiv, Equiv.piEquivPiSubtypeProd]

theorem embedOp_eq {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w = (M ⊗ₖ (1 : Matrix ({i : Fin n // i ∉ Set.range w} → Bool)
      ({i : Fin n // i ∉ Set.range w} → Bool) ℂ)).submatrix (splitEquiv w) (splitEquiv w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, kroneckerMap_apply, splitEquiv_fst,
    splitEquiv_snd, Matrix.one_apply]
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos, mul_one]
    funext i; exact h i.1 i.2
  · rw [if_neg h, if_neg, mul_zero]
    intro h'; apply h; intro a ha; exact congrFun h' ⟨a, ha⟩

theorem embedOp_mem_unitaryGroup {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [embedOp_eq, Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hM
  rw [hM, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

theorem circuit_unitary_mem {S : Set Gate} (hS : ∀ g ∈ S, g.IsUnitary) {n : ℕ} (c : Circuit S n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  unfold Circuit.unitary
  apply Submonoid.list_prod_mem
  intro M hM
  simp only [List.mem_reverse, List.mem_map] at hM
  obtain ⟨g, _, rfl⟩ := hM
  exact embedOp_mem_unitaryGroup _ _ (hS _ g.mem)

theorem lc_unitary_mem {S : Set Gate} (hS : ∀ g ∈ S, g.IsUnitary) {n : ℕ} (c : LayeredCircuit S n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ :=
  circuit_unitary_mem hS _

theorem lc_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.unitary (c₁ ++ c₂) = c₂.unitary * c₁.unitary := by
  simp [LayeredCircuit.unitary, LayeredCircuit.toCircuit, Circuit.unitary, List.map_append,
    List.flatten_append, List.reverse_append, List.prod_append]

theorem lc_depth_append {S : Set Gate} {n : ℕ} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.depth (c₁ ++ c₂) = c₁.depth + c₂.depth := by
  simp [LayeredCircuit.depth]

theorem lc_size_append {S : Set Gate} {n : ℕ} (c₁ c₂ : LayeredCircuit S n) :
    LayeredCircuit.size (c₁ ++ c₂) = c₁.size + c₂.size := by
  simp [LayeredCircuit.size]

/-! ## The Hadamard layer on wire 0 -/

def w0 (a : ℕ) : Fin 1 ↪ Fin (1 + a) := ⟨Fin.castAdd a, Fin.castAdd_injective 1 a⟩

noncomputable def hLayer (G : Set Gate) (hH : Gate.ofMatrix1 hadamard ∈ G) (a : ℕ) : Layer G (1 + a) :=
  ⟨[⟨Gate.ofMatrix1 hadamard, hH, w0 a⟩], by simp⟩

/-- `H` as a one-qubit-register matrix -/
noncomputable def H1 : Matrix (Qubits 1) (Qubits 1) ℂ :=
  hadamard.submatrix (fun b => b 0) (fun b => b 0)

theorem hLayer_unitary (G : Set Gate) (hH : Gate.ofMatrix1 hadamard ∈ G) (a : ℕ) :
    LayeredCircuit.unitary [hLayer G hH a] = embedOp H1 (w0 a) := by
  simp [LayeredCircuit.unitary, LayeredCircuit.toCircuit, Circuit.unitary, hLayer, H1,
    Gate.ofMatrix1]

theorem hLayer_depth (G : Set Gate) (hH : Gate.ofMatrix1 hadamard ∈ G) (a : ℕ) :
    LayeredCircuit.depth [hLayer G hH a] = 1 := rfl

theorem hLayer_size (G : Set Gate) (hH : Gate.ofMatrix1 hadamard ∈ G) (a : ℕ) :
    LayeredCircuit.size [hLayer G hH a] = 1 := rfl

/-! ## Gates on wire 0 act on the system qubit -/

theorem cond_w0 (a : ℕ) (z y : Qubits (1 + a)) :
    (∀ i : Fin (1 + a), i ∉ Set.range (w0 a) → z i = y i) ↔
      (qubitsAppendEquiv 1 a z).2 = (qubitsAppendEquiv 1 a y).2 := by
  constructor
  · intro h
    funext j
    simp only [qubitsAppendEquiv, Equiv.coe_fn_mk]
    apply h
    rintro ⟨i, hi⟩
    simp only [w0, Function.Embedding.coeFn_mk] at hi
    have h1 := congrArg Fin.val hi
    simp at h1
    omega
  · intro h i hi
    refine Fin.addCases (fun i' => ?_) (fun j => ?_) i hi
    · intro hi'; exact absurd ⟨i', rfl⟩ hi'
    · intro _
      have := congrFun h j
      simpa [qubitsAppendEquiv] using this

theorem embedOp_w0_apply (a : ℕ) (M : Matrix (Qubits 1) (Qubits 1) ℂ) (z y : Qubits (1 + a)) :
    embedOp M (w0 a) z y = if (qubitsAppendEquiv 1 a z).2 = (qubitsAppendEquiv 1 a y).2 then
      M (qubitsAppendEquiv 1 a z).1 (qubitsAppendEquiv 1 a y).1 else 0 := by
  simp only [embedOp, Matrix.of_apply]
  rw [if_congr (cond_w0 a z y) rfl rfl]
  rfl

theorem act_embed_w0 (M : Matrix (Qubits 1) (Qubits 1) ℂ) (ψ : EuclideanSpace ℂ (Qubits 1)) (a : ℕ) :
    act (embedOp M (w0 a)) (zeroAncillaVec ψ a) = zeroAncillaVec (act M ψ) a := by
  ext z
  simp only [act, zeroAncillaVec, PiLp.toLp_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  rw [← (qubitsAppendEquiv 1 a).symm.sum_comp]
  simp only [Equiv.apply_symm_apply, embedOp_w0_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (qubitsAppendEquiv 1 a z).2]
  · by_cases h : (qubitsAppendEquiv 1 a z).2 = fun _ => false
    · simp [h]
    · simp [h]
  · intro v _ hv
    apply Finset.sum_eq_zero; intro u _
    simp [Ne.symm hv]
  · simp

end L6


namespace L6E

open Complex

noncomputable def Mrot (α β γ : ℝ) : Matrix Bool Bool ℂ :=
  ShendeQSD.Synthesis.rz α * QAlgorithms.hadamard * ShendeQSD.Synthesis.rz β * QAlgorithms.hadamard * ShendeQSD.Synthesis.rz γ

theorem r2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast; ring

theorem expsplit (s t : ℝ) : Complex.exp (((s + t : ℝ) : ℂ) * I) =
    Complex.exp ((s : ℂ) * I) * Complex.exp ((t : ℂ) * I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem cos_exp (t : ℝ) : ((Real.cos t : ℝ) : ℂ) =
    (Complex.exp ((t : ℂ) * I) + Complex.exp ((-t : ℝ) * I)) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf

theorem sin_exp (t : ℝ) : ((Real.sin t : ℝ) : ℂ) =
    (Complex.exp ((-t : ℝ) * I) - Complex.exp ((t : ℂ) * I)) * I / 2 := by
  rw [Complex.ofReal_sin, Complex.sin]; push_cast; ring_nf

theorem Mrot_ff (α β γ : ℝ) :
    Mrot α β γ false false = Complex.exp (((-(α + γ) / 2 : ℝ) : ℂ) * I) * ((Real.cos (β / 2) : ℝ) : ℂ) := by
  rw [cos_exp, show ((-(α + γ) / 2 : ℝ) : ℂ) * I = (-((α : ℂ) / 2 * I)) + (-((γ : ℂ) / 2 * I)) by
    push_cast; ring, Complex.exp_add]
  simp only [Mrot, Matrix.mul_apply, Fintype.sum_bool, ShendeQSD.Synthesis.rz, Matrix.diagonal_apply,
    QAlgorithms.hadamard, Matrix.of_apply]
  simp
  have hr := r2
  linear_combination (Complex.exp (-((α : ℂ) / 2 * I)) * Complex.exp (-((γ : ℂ) / 2 * I)) *
    (Complex.exp ((β : ℂ) / 2 * I) + Complex.exp (-((β : ℂ) / 2 * I)))) * hr

theorem Mrot_tf (α β γ : ℝ) :
    Mrot α β γ true false =
      -I * Complex.exp ((((α - γ) / 2 : ℝ) : ℂ) * I) * ((Real.sin (β / 2) : ℝ) : ℂ) := by
  rw [sin_exp, show (((α - γ) / 2 : ℝ) : ℂ) * I = ((α : ℂ) / 2 * I) + (-((γ : ℂ) / 2 * I)) by
    push_cast; ring, Complex.exp_add]
  simp only [Mrot, Matrix.mul_apply, Fintype.sum_bool, ShendeQSD.Synthesis.rz, Matrix.diagonal_apply,
    QAlgorithms.hadamard, Matrix.of_apply]
  simp
  have hr := r2
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp ((α : ℂ) / 2 * I) * Complex.exp (-((γ : ℂ) / 2 * I)) *
    (Complex.exp (-((β : ℂ) / 2 * I)) - Complex.exp ((β : ℂ) / 2 * I))) * hr +
    (Complex.exp ((α : ℂ) / 2 * I) * Complex.exp (-((γ : ℂ) / 2 * I)) *
    (Complex.exp (-((β : ℂ) / 2 * I)) - Complex.exp ((β : ℂ) / 2 * I)) / 2) * hI

theorem Mrot_ft (α β γ : ℝ) :
    Mrot α β γ false true =
      -I * Complex.exp (((-(α - γ) / 2 : ℝ) : ℂ) * I) * ((Real.sin (β / 2) : ℝ) : ℂ) := by
  rw [sin_exp, show ((-(α - γ) / 2 : ℝ) : ℂ) * I = (-((α : ℂ) / 2 * I)) + ((γ : ℂ) / 2 * I) by
    push_cast; ring, Complex.exp_add]
  simp only [Mrot, Matrix.mul_apply, Fintype.sum_bool, ShendeQSD.Synthesis.rz, Matrix.diagonal_apply,
    QAlgorithms.hadamard, Matrix.of_apply]
  simp
  have hr := r2
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp (-((α : ℂ) / 2 * I)) * Complex.exp ((γ : ℂ) / 2 * I) *
    (Complex.exp (-((β : ℂ) / 2 * I)) - Complex.exp ((β : ℂ) / 2 * I))) * hr +
    (Complex.exp (-((α : ℂ) / 2 * I)) * Complex.exp ((γ : ℂ) / 2 * I) *
    (Complex.exp (-((β : ℂ) / 2 * I)) - Complex.exp ((β : ℂ) / 2 * I)) / 2) * hI

theorem Mrot_tt (α β γ : ℝ) :
    Mrot α β γ true true = Complex.exp ((((α + γ) / 2 : ℝ) : ℂ) * I) * ((Real.cos (β / 2) : ℝ) : ℂ) := by
  rw [cos_exp, show (((α + γ) / 2 : ℝ) : ℂ) * I = ((α : ℂ) / 2 * I) + ((γ : ℂ) / 2 * I) by
    push_cast; ring, Complex.exp_add]
  simp only [Mrot, Matrix.mul_apply, Fintype.sum_bool, ShendeQSD.Synthesis.rz, Matrix.diagonal_apply,
    QAlgorithms.hadamard, Matrix.of_apply]
  simp
  have hr := r2
  linear_combination (Complex.exp ((α : ℂ) / 2 * I) * Complex.exp ((γ : ℂ) / 2 * I) *
    (Complex.exp ((β : ℂ) / 2 * I) + Complex.exp (-((β : ℂ) / 2 * I)))) * hr

theorem exp_neg_conj (t : ℝ) :
    Complex.exp (((-t : ℝ) : ℂ) * I) = (starRingEnd ℂ) (Complex.exp ((t : ℂ) * I)) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

theorem euler_bool (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ φ α β γ : ℝ, U = Complex.exp ((φ : ℂ) * I) • Mrot α β γ := by
  have hU' := Matrix.mem_unitaryGroup_iff'.mp hU
  have e00 := congrFun (congrFun hU' false) false
  have e01 := congrFun (congrFun hU' false) true
  have e11 := congrFun (congrFun hU' true) true
  simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.one_apply] at e00 e01 e11
  simp at e00 e01 e11
  set u := U false false with hu
  set v := U true false with hv
  set x := U false true with hx
  set y := U true true with hy
  -- e00 : conj u * u + conj v * v = 1, e01 : conj u * x + conj v * y = 0, e11 : ...
  set δ := u * y - x * v with hδ
  have hx' : x = -δ * (starRingEnd ℂ) v := by
    linear_combination (-x) * e00 + u * e01
  have hy' : y = δ * (starRingEnd ℂ) u := by
    linear_combination (-y) * e00 + v * e01
  have hδ1 : (starRingEnd ℂ) δ * δ = 1 := by
    have h11 := e11
    rw [hx', hy'] at h11
    simp only [map_mul, map_neg, Complex.conj_conj] at h11
    linear_combination h11 - ((starRingEnd ℂ) δ * δ) * e00
  have hnδ : ‖δ‖ = 1 := by
    have h := hδ1
    rw [Complex.conj_mul'] at h
    have h2 : (‖δ‖ : ℝ) ^ 2 = 1 := by exact_mod_cast h
    have h3 : 0 ≤ ‖δ‖ := norm_nonneg _
    nlinarith
  set φ := Complex.arg δ / 2 with hφ
  set ω := Complex.exp ((φ : ℂ) * I) with hω
  have hωω : ω * ω = δ := by
    rw [hω, ← Complex.exp_add]
    have := Complex.norm_mul_exp_arg_mul_I δ
    rw [hnδ, Complex.ofReal_one, one_mul] at this
    rw [← this]; congr 1; rw [hφ]; push_cast; ring
  have hωc : ω * (starRingEnd ℂ) ω = 1 := by
    rw [Complex.mul_conj', hω, Complex.norm_exp_ofReal_mul_I]; simp
  set A := (starRingEnd ℂ) ω * u with hA
  set B := (starRingEnd ℂ) ω * v with hB
  have hnA : ‖A‖ = ‖u‖ := by
    rw [hA, norm_mul, Complex.norm_conj, hω, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnB : ‖B‖ = ‖v‖ := by
    rw [hB, norm_mul, Complex.norm_conj, hω, Complex.norm_exp_ofReal_mul_I, one_mul]
  have huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
    have h := e00
    rw [Complex.conj_mul', Complex.conj_mul'] at h
    have h' : ‖v‖ ^ 2 + ‖u‖ ^ 2 = 1 := by exact_mod_cast h
    linarith
  have hA1 : ‖A‖ ≤ 1 := by
    rw [hnA]; nlinarith [norm_nonneg u, norm_nonneg v]
  have hA0 : -1 ≤ ‖A‖ := by linarith [norm_nonneg A]
  have hcos : Real.cos (Real.arccos ‖A‖) = ‖A‖ := Real.cos_arccos hA0 hA1
  have hsin : Real.sin (Real.arccos ‖A‖) = ‖B‖ := by
    rw [Real.sin_arccos, hnA, hnB]
    rw [show 1 - ‖u‖ ^ 2 = ‖v‖ ^ 2 by linarith]
    exact Real.sqrt_sq (norm_nonneg v)
  set p := Complex.arg A with hp
  set q := Complex.arg (I * B) with hq
  have hpA : Complex.exp ((p : ℂ) * I) * ((‖A‖ : ℝ) : ℂ) = A := by
    rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I A
  have hqB : Complex.exp ((q : ℂ) * I) * ((‖B‖ : ℝ) : ℂ) = I * B := by
    have := Complex.norm_mul_exp_arg_mul_I (I * B)
    rw [norm_mul, Complex.norm_I, one_mul] at this
    rw [mul_comm]; exact this
  refine ⟨φ, q - p, 2 * Real.arccos ‖A‖, -p - q, ?_⟩
  ext i j
  cases i <;> cases j
  · -- false false
    change u = _
    rw [Matrix.smul_apply, Mrot_ff, smul_eq_mul]
    rw [show -(q - p + (-p - q)) / 2 = p by ring, show 2 * Real.arccos ‖A‖ / 2 = Real.arccos ‖A‖ by ring,
      hcos, hpA, hA, ← mul_assoc, hωc, one_mul]
  · -- false true
    change x = _
    rw [Matrix.smul_apply, Mrot_ft, smul_eq_mul]
    rw [show -(q - p - (-p - q)) / 2 = -q by ring, show 2 * Real.arccos ‖A‖ / 2 = Real.arccos ‖A‖ by ring,
      hsin, exp_neg_conj]
    have : (starRingEnd ℂ) (Complex.exp ((q : ℂ) * I)) * ((‖B‖ : ℝ) : ℂ) =
        (starRingEnd ℂ) (I * B) := by
      rw [← hqB, map_mul, Complex.conj_ofReal]
    rw [mul_assoc, this, hx', ← hωω, hB]
    simp only [map_mul, Complex.conj_I, Complex.conj_conj]
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (-(ω * ω * (starRingEnd ℂ) v)) * hI
  · -- true false
    change v = _
    rw [Matrix.smul_apply, Mrot_tf, smul_eq_mul]
    rw [show (q - p - (-p - q)) / 2 = q by ring, show 2 * Real.arccos ‖A‖ / 2 = Real.arccos ‖A‖ by ring,
      hsin, mul_assoc, hqB, hB]
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (ω * (starRingEnd ℂ) ω * v) * hI - v * hωc
  · -- true true
    change y = _
    rw [Matrix.smul_apply, Mrot_tt, smul_eq_mul]
    rw [show (q - p + (-p - q)) / 2 = -p by ring, show 2 * Real.arccos ‖A‖ / 2 = Real.arccos ‖A‖ by ring,
      hcos, exp_neg_conj]
    have : (starRingEnd ℂ) (Complex.exp ((p : ℂ) * I)) * ((‖A‖ : ℝ) : ℂ) = (starRingEnd ℂ) A := by
      conv_rhs => rw [← hpA]
      rw [map_mul, Complex.conj_ofReal]
    rw [this, hy', ← hωω, hA]
    simp only [map_mul, Complex.conj_conj]
    ring

/-- `Qubits 1 ≃ Bool` -/
def e1 : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun x := fun _ => x
  left_inv b := by funext i; fin_cases i; rfl
  right_inv x := rfl

theorem submatrix_e1_mul (P Q : Matrix Bool Bool ℂ) :
    (P * Q).submatrix e1 e1 = P.submatrix e1 e1 * Q.submatrix e1 e1 :=
  (Matrix.submatrix_mul_equiv P Q e1 e1 e1).symm

theorem unitary_submatrix_equiv {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (e : m ≃ n) (U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    U.submatrix e e ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv]
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hU
  rw [hU, Matrix.submatrix_one_equiv]

theorem rz_unitary (θ : ℝ) : ShendeQSD.Synthesis.rz θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  cases i <;> cases j <;>
    simp [ShendeQSD.Synthesis.rz, Matrix.mul_apply, Fintype.sum_bool, Matrix.diagonal_apply,
      Matrix.star_apply, ← Complex.exp_conj, ← Complex.exp_add, Complex.conj_ofReal]
  all_goals (rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]; simp)

theorem had_unitary : QAlgorithms.hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hr := r2
  ext i j
  cases i <;> cases j <;>
    simp [QAlgorithms.hadamard, Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply]
  all_goals linear_combination 2 * hr

theorem euler_q1 (U : Matrix (Qubits 1) (Qubits 1) ℂ) (hU : U ∈ Matrix.unitaryGroup (Qubits 1) ℂ) :
    ∃ φ α β γ : ℝ, U = Complex.exp ((φ : ℂ) * I) •
      (rzQ α * L6.H1 * rzQ β * L6.H1 * rzQ γ) := by
  have hU' : U.submatrix e1.symm e1.symm ∈ Matrix.unitaryGroup Bool ℂ :=
    unitary_submatrix_equiv e1.symm U hU
  obtain ⟨φ, α, β, γ, h⟩ := euler_bool _ hU'
  refine ⟨φ, α, β, γ, ?_⟩
  have hUU : U = (U.submatrix e1.symm e1.symm).submatrix e1 e1 := by
    rw [Matrix.submatrix_submatrix]; simp
  rw [hUU, h, Matrix.submatrix_smul]
  congr 1

theorem rzQ_unitary (θ : ℝ) : rzQ θ ∈ Matrix.unitaryGroup (Qubits 1) ℂ :=
  unitary_submatrix_equiv e1 _ (rz_unitary θ)

theorem H1_unitary : L6.H1 ∈ Matrix.unitaryGroup (Qubits 1) ℂ :=
  unitary_submatrix_equiv e1 _ had_unitary

end L6E

namespace L6

open Complex

theorem act_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    act (A * B) v = act A (act B v) := by
  simp [act, Matrix.mulVec_mulVec]

theorem act_sub {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (v w : EuclideanSpace ℂ ι) :
    act A (v - w) = act A v - act A w := by
  simp [act, Matrix.mulVec_sub]

theorem act_smul {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    act A (c • v) = c • act A v := by
  simp [act, Matrix.mulVec_smul]

theorem act_smul_mat {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (v : EuclideanSpace ℂ ι) :
    act (c • A) v = c • act A v := by
  simp [act, Matrix.smul_mulVec]

theorem zav_smul (ψ : EuclideanSpace ℂ (Qubits 1)) (a : ℕ) (c : ℂ) :
    zeroAncillaVec (c • ψ) a = c • zeroAncillaVec ψ a := by
  ext z
  simp only [zeroAncillaVec, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- one approximate gate after an approximate prefix -/
theorem step {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (hM : M ∈ Matrix.unitaryGroup ι ℂ) (w u v : EuclideanSpace ℂ ι) (c c' : ℂ) (hc : ‖c‖ = 1) :
    ‖act M w - (c * c') • v‖ ≤ ‖w - c • u‖ + ‖act M u - c' • v‖ := by
  have : act M w - (c * c') • v = act M (w - c • u) + c • (act M u - c' • v) := by
    rw [act_sub, act_smul, smul_sub, mul_smul]; abel
  rw [this]
  calc ‖act M (w - c • u) + c • (act M u - c' • v)‖
      ≤ ‖act M (w - c • u)‖ + ‖c • (act M u - c' • v)‖ := norm_add_le _ _
    _ = ‖w - c • u‖ + ‖act M u - c' • v‖ := by
        rw [act_norm_of_mem_unitaryGroup hM, norm_smul, hc, one_mul]

theorem hstep (a : ℕ) (w : EuclideanSpace ℂ (Qubits (1 + a))) (φ : EuclideanSpace ℂ (Qubits 1)) (c : ℂ) :
    ‖act (embedOp H1 (w0 a)) w - c • zeroAncillaVec (act H1 φ) a‖ = ‖w - c • zeroAncillaVec φ a‖ := by
  rw [← act_embed_w0, ← act_smul, ← act_sub,
    act_norm_of_mem_unitaryGroup (embedOp_mem_unitaryGroup _ _ L6E.H1_unitary)]

end L6

open L6 in
/-- **Lemma 6 (Reduction from Single-Qubit Synthesis to `R_z(θ)` Synthesis)** (Vasconcelos,
*Depth-Optimal Quantum Compilation*, arXiv:2609.34659, Lemma 6, pp.26–27). -/
theorem solution (G : Set Gate) (hH : Gate.ofMatrix1 hadamard ∈ G) (hG : ∀ g ∈ G, g.IsUnitary)
    (a d s : ℝ → ℕ)
    (hsyn : ∀ θ η : ℝ, 0 < η → η < 1 →
      ∃ c : LayeredCircuit G (1 + a η),
        c.depth ≤ d η ∧ c.size ≤ s η ∧ CleanlyApprox c.unitary (rzQ θ) η) :
    ∀ U ∈ Matrix.unitaryGroup (Qubits 1) ℂ, ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ c : LayeredCircuit G (1 + a (ε / 3)),
        CleanlyApprox c.unitary U ε ∧
        c.depth ≤ 3 * d (ε / 3) + 2 ∧ c.size ≤ 3 * s (ε / 3) + 2 := by
  intro U hU ε hε0 hε1
  have hη0 : 0 < ε / 3 := by positivity
  have hη1 : ε / 3 < 1 := by linarith
  obtain ⟨φ, α, β, γ, hEuler⟩ := L6E.euler_q1 U hU
  obtain ⟨cα, hdα, hsα, θα, hAα⟩ := hsyn α (ε / 3) hη0 hη1
  obtain ⟨cβ, hdβ, hsβ, θβ, hAβ⟩ := hsyn β (ε / 3) hη0 hη1
  obtain ⟨cγ, hdγ, hsγ, θγ, hAγ⟩ := hsyn γ (ε / 3) hη0 hη1
  refine ⟨cγ ++ [hLayer G hH (a (ε / 3))] ++ cβ ++ [hLayer G hH (a (ε / 3))] ++ cα, ?_, ?_, ?_⟩
  · refine ⟨θα + θβ + θγ - φ, fun ψ => ?_⟩
    simp only [lc_unitary_append, hLayer_unitary]
    simp only [act_mul]
    -- the ideal intermediate states
    set ψ1 := act (rzQ γ) ψ with hψ1
    set ψ2 := act H1 ψ1 with hψ2
    set ψ3 := act (rzQ β) ψ2 with hψ3
    set ψ4 := act H1 ψ3 with hψ4
    set ψ5 := act (rzQ α) ψ4 with hψ5
    have hUψ : act U ψ = Complex.exp ((φ : ℂ) * Complex.I) • ψ5 := by
      rw [hEuler, act_smul_mat]
      simp only [act_mul]
      rfl
    have n2 : ‖ψ2‖ = ‖ψ‖ := by
      rw [hψ2, act_norm_of_mem_unitaryGroup L6E.H1_unitary, hψ1,
        act_norm_of_mem_unitaryGroup (L6E.rzQ_unitary γ)]
    have n4 : ‖ψ4‖ = ‖ψ‖ := by
      rw [hψ4, act_norm_of_mem_unitaryGroup L6E.H1_unitary, hψ3,
        act_norm_of_mem_unitaryGroup (L6E.rzQ_unitary β), n2]
    have hphase : Complex.exp (((θα + θβ + θγ - φ : ℝ) : ℂ) * Complex.I) •
        zeroAncillaVec (Complex.exp ((φ : ℂ) * Complex.I) • ψ5) (a (ε / 3)) =
        ((Complex.exp ((θγ : ℂ) * Complex.I) * Complex.exp ((θβ : ℂ) * Complex.I)) * Complex.exp ((θα : ℂ) * Complex.I)) •
          zeroAncillaVec ψ5 (a (ε / 3)) := by
      rw [zav_smul, smul_smul]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hUψ, hphase]
    have nγ : ‖Complex.exp ((θγ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θγ
    have nβγ : ‖Complex.exp ((θγ : ℂ) * Complex.I) * Complex.exp ((θβ : ℂ) * Complex.I)‖ = 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
    have e1 := hAγ ψ
    have e3 := hAβ ψ2
    have e5 := hAα ψ4
    rw [n4, ← hψ5] at e5
    rw [n2, ← hψ3] at e3
    rw [← hψ1] at e1
    set w1 := act cγ.unitary (zeroAncillaVec ψ (a (ε / 3))) with hw1
    set w2 := act (embedOp H1 (w0 (a (ε / 3)))) w1 with hw2
    set w3 := act cβ.unitary w2 with hw3
    set w4 := act (embedOp H1 (w0 (a (ε / 3)))) w3 with hw4
    have s5 := step cα.unitary (lc_unitary_mem hG cα) w4 (zeroAncillaVec ψ4 (a (ε / 3))) (zeroAncillaVec ψ5 (a (ε / 3)))
      (Complex.exp ((θγ : ℂ) * Complex.I) * Complex.exp ((θβ : ℂ) * Complex.I))
      (Complex.exp ((θα : ℂ) * Complex.I)) nβγ
    have s4 := hstep (a (ε / 3)) w3 ψ3
      (Complex.exp ((θγ : ℂ) * Complex.I) * Complex.exp ((θβ : ℂ) * Complex.I))
    have s3 := step cβ.unitary (lc_unitary_mem hG cβ) w2 (zeroAncillaVec ψ2 (a (ε / 3))) (zeroAncillaVec ψ3 (a (ε / 3)))
      (Complex.exp ((θγ : ℂ) * Complex.I)) (Complex.exp ((θβ : ℂ) * Complex.I)) nγ
    have s2 := hstep (a (ε / 3)) w1 ψ1 (Complex.exp ((θγ : ℂ) * Complex.I))
    have hnn : 0 ≤ ‖ψ‖ := norm_nonneg _
    linarith [s5, s4, s3, s2, e5, e3, e1]
  · simp only [lc_depth_append, hLayer_depth]; omega
  · simp only [lc_size_append, hLayer_size]; omega
