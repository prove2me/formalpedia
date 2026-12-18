-- Prove2me | solution 1 for FTOneShotEnt.claim_5_1_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:25:24.703655+00:00
-- url     : https://prove2.me/submissions/6d5909b0-2cb7-419d-816e-0395a6bf2633

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
open MeasureTheory

open FTOneShotEnt

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CP

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Tensor products of single-qubit operators -/

theorem tensorOp_mul (A B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun v => A v * B v) := by
  ext i j
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorOp_smul (c : V → ℂ) (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp (fun v => c v • A v) = (∏ v, c v) • tensorOp A := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem conjTranspose_tensorOp (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun v => (A v)ᴴ) := by
  ext i j
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

theorem trace_tensorOp (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    trace (tensorOp A) = ∏ v, trace (A v) := by
  simp only [Matrix.trace, tensorOp, Matrix.diag, Matrix.of_apply]
  rw [Fintype.prod_sum]

/-! ## Paulis -/

theorem pmat_I : (Pauli.I).mat = 1 := by
  simp [Pauli.mat, Pauli.I]

theorem trace_pmat_mul (P Q : Pauli) :
    trace ((P.mat)ᴴ * Q.mat) = if P = Q then 2 else 0 := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pauli.mat, matX, matZ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply] <;> norm_num

theorem trace_pmat (P : Pauli) : trace P.mat = if P = Pauli.I then 2 else 0 := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    simp [Pauli.mat, Pauli.I, matX, matZ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] <;>
    norm_num

theorem trace_pauliOp_mul (P Q : V → Pauli) :
    trace ((pauliOp P)ᴴ * pauliOp Q) = if P = Q then (2 : ℂ) ^ Fintype.card V else 0 := by
  unfold pauliOp
  rw [conjTranspose_tensorOp, tensorOp_mul, trace_tensorOp]
  simp only [trace_pmat_mul]
  rw [Finset.prod_ite_zero]
  by_cases h : P = Q
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext v; exact hh v (Finset.mem_univ v)

theorem pauliOp_unique {c c' : ℂ} {Q Q' : V → Pauli} (hc : c ≠ 0)
    (h : c • pauliOp Q = c' • pauliOp Q') : Q = Q' := by
  by_contra hne
  have h1 := congrArg (fun M => trace ((pauliOp Q)ᴴ * M)) h
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_pos rfl, if_neg hne,
    smul_zero, smul_eq_mul] at h1
  have : (2 : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ two_ne_zero
  exact hc (by simpa [this] using h1)

theorem pmat_unique {c : ℂ} {Q : Pauli} (h : (1 : Matrix (Fin 2) (Fin 2) ℂ) = c • Q.mat) :
    Q = Pauli.I := by
  by_contra hne
  have h1 := congrArg trace h
  rw [Matrix.trace_smul, trace_pmat, if_neg hne, smul_zero] at h1
  simp [Matrix.trace, Fin.sum_univ_two] at h1
  try norm_num at h1

theorem pmat_ne_zero (P : Pauli) : P.mat ≠ 0 := by
  intro h
  have := trace_pmat_mul P P
  rw [h, Matrix.mul_zero, Matrix.trace_zero, if_pos rfl] at this
  norm_num at this

/-! ## Conjugation by a single-qubit gate -/

theorem conj_onQubit (q : V) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsClifford1 U) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q₀ : Pauli,
      onQubit q U * pauliOp P * (onQubit q U)ᴴ = c • pauliOp (Function.update P q Q₀) ∧
      (P q = Pauli.I → Q₀ = Pauli.I) := by
  obtain ⟨Q₀, c, hc⟩ := hU.2 (P q)
  have hUu : Uᴴ * U = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hUu' : U * Uᴴ = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    have : (P q).mat = Uᴴ * (U * (P q).mat * Uᴴ) * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUu, Matrix.one_mul, Matrix.mul_assoc, hUu,
        Matrix.mul_one]
    rw [hc, Matrix.mul_zero, Matrix.zero_mul] at this
    exact pmat_ne_zero _ this
  refine ⟨c, hc0, Q₀, ?_, ?_⟩
  · unfold onQubit pauliOp
    rw [conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul]
    have : (fun v => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v * (P v).mat *
        (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v)ᴴ) =
        fun v => (if v = q then c else 1) • (Function.update P q Q₀ v).mat := by
      funext v
      by_cases hv : v = q
      · subst hv; simp [hc]
      · simp [Function.update_of_ne hv, hv]
    rw [this, tensorOp_smul, Finset.prod_ite_eq' Finset.univ q, if_pos (Finset.mem_univ _)]
  · intro hP
    rw [hP, pmat_I, Matrix.mul_one, hUu'] at hc
    exact pmat_unique hc

/-! ## Two-site operators -/

/-- an operator of the form `M ⊗ (⊗_{v ∉ {q₁,q₂}} G v)` -/
def TS (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (G : V → Matrix (Fin 2) (Fin 2) ℂ) :
    Op V :=
  Matrix.of fun i j => M (i q₁, i q₂) (j q₁, j q₂) *
    ∏ v, (if v = q₁ ∨ v = q₂ then 1 else G v (i v) (j v))

theorem prod_split {q₁ q₂ : V} (hq : q₁ ≠ q₂) (h : V → ℂ) :
    ∏ v, h v = h q₁ * h q₂ * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  have hpair : Finset.univ.filter (fun v => v = q₁ ∨ v = q₂) = {q₁, q₂} := by
    ext v; simp
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v = q₁ ∨ v = q₂), hpair,
    Finset.prod_pair hq]

theorem onPair_eq_TS (q₁ q₂ : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    onPair q₁ q₂ U = TS q₁ q₂ U (fun _ => 1) := by
  ext i j
  simp [onPair, TS, Matrix.one_apply]

theorem pauliOp_eq_TS {q₁ q₂ : V} (hq : q₁ ≠ q₂) (P : V → Pauli) :
    pauliOp P = TS q₁ q₂ (Matrix.kroneckerMap (· * ·) (P q₁).mat (P q₂).mat) (fun v => (P v).mat) := by
  ext i j
  simp only [pauliOp, tensorOp, TS, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [prod_split hq]

theorem TS_conjTranspose (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (TS q₁ q₂ M G)ᴴ = TS q₁ q₂ Mᴴ (fun v => (G v)ᴴ) := by
  ext i j
  simp only [TS, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem TS_smul (q₁ q₂ : V) (c : ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G : V → Matrix (Fin 2) (Fin 2) ℂ) : TS q₁ q₂ (c • M) G = c • TS q₁ q₂ M G := by
  ext i j
  simp [TS, mul_assoc]

theorem TS_congr (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G G' : V → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ v, v ≠ q₁ → v ≠ q₂ → G v = G' v) :
    TS q₁ q₂ M G = TS q₁ q₂ M G' := by
  ext i j
  simp only [TS, Matrix.of_apply]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · push_neg at hv; rw [h v hv.1 hv.2]

theorem sum_split {q₁ q₂ : V} (hq : q₁ ≠ q₂) (f : Fin 2 × Fin 2 → ℂ) (h : V → Fin 2 → ℂ) :
    ∑ j : V → Fin 2, f (j q₁, j q₂) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v (j v)) =
      (∑ ab, f ab) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else ∑ c, h v c) := by
  have key : ∀ j : V → Fin 2, f (j q₁, j q₂) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v (j v)) =
      ∑ ab : Fin 2 × Fin 2, f ab * ∏ v, (if v = q₁ then (if j v = ab.1 then 1 else 0)
        else if v = q₂ then (if j v = ab.2 then 1 else 0) else h v (j v)) := by
    intro j
    rw [Finset.sum_eq_single (j q₁, j q₂)]
    · congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases h1 : v = q₁
      · subst h1; simp
      · by_cases h2 : v = q₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    · intro ab _ hab
      apply mul_eq_zero_of_right
      by_cases ha : j q₁ = ab.1
      · have hb : j q₂ ≠ ab.2 := by
          intro hb; apply hab; ext <;> simp [ha, hb]
        apply Finset.prod_eq_zero (Finset.mem_univ q₂)
        simp [hq.symm, hb]
      · apply Finset.prod_eq_zero (Finset.mem_univ q₁)
        simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun v c => if v = q₁ then (if c = ab.1 then (1 : ℂ) else 0)
    else if v = q₂ then (if c = ab.2 then 1 else 0) else h v c)]
  congr 1
  rw [prod_split hq]
  simp only [if_pos rfl, hq.symm, if_false, if_true, Finset.sum_ite_eq', Finset.mem_univ, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h1 : v = q₁
  · simp [h1]
  · by_cases h2 : v = q₂
    · simp [h2]
    · simp [h1, h2]

theorem TS_mul {q₁ q₂ : V} (hq : q₁ ≠ q₂) (M M' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G G' : V → Matrix (Fin 2) (Fin 2) ℂ) :
    TS q₁ q₂ M G * TS q₁ q₂ M' G' = TS q₁ q₂ (M * M') (fun v => G v * G' v) := by
  ext i k
  simp only [TS, Matrix.mul_apply, Matrix.of_apply]
  have e : ∀ j : V → Fin 2,
      M (i q₁, i q₂) (j q₁, j q₂) * (∏ v, if v = q₁ ∨ v = q₂ then 1 else G v (i v) (j v)) *
      (M' (j q₁, j q₂) (k q₁, k q₂) * ∏ v, if v = q₁ ∨ v = q₂ then 1 else G' v (j v) (k v)) =
      (fun ab => M (i q₁, i q₂) ab * M' ab (k q₁, k q₂)) (j q₁, j q₂) *
        ∏ v, (if v = q₁ ∨ v = q₂ then 1 else
          (fun v c => G v (i v) c * G' v c (k v)) v (j v)) := by
    intro j
    simp only
    rw [show (∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G v (i v) (j v) * G' v (j v) (k v)) =
      (∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G v (i v) (j v)) *
      ∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G' v (j v) (k v) by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        split_ifs <;> simp]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, sum_split hq (fun ab => M (i q₁, i q₂) ab * M' ab (k q₁, k q₂))
    (fun v c => G v (i v) c * G' v c (k v))]

theorem kron_ne_zero (P Q : Pauli) : Matrix.kroneckerMap (· * ·) P.mat Q.mat ≠ 0 := by
  intro h
  have h1 := congrArg (fun M => trace ((Matrix.kroneckerMap (· * ·) P.mat Q.mat)ᴴ * M)) h
  simp only [Matrix.mul_zero, Matrix.trace_zero] at h1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    trace_pmat_mul, trace_pmat_mul, if_pos rfl, if_pos rfl] at h1
  norm_num at h1

theorem conj_onPair {q₁ q₂ : V} (hq : q₁ ≠ q₂) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : IsClifford2 U) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ P' Q' : Pauli,
      onPair q₁ q₂ U * pauliOp P * (onPair q₁ q₂ U)ᴴ =
        c • pauliOp (Function.update (Function.update P q₁ P') q₂ Q') ∧
      (P q₁ = Pauli.I → P q₂ = Pauli.I → P' = Pauli.I ∧ Q' = Pauli.I) := by
  obtain ⟨P', Q', c, hc⟩ := hU.2 (P q₁) (P q₂)
  have hUu : Uᴴ * U = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hUu' : U * Uᴴ = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    set K := Matrix.kroneckerMap (· * ·) (P q₁).mat (P q₂).mat
    have : K = Uᴴ * (U * K * Uᴴ) * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUu, Matrix.one_mul, Matrix.mul_assoc, hUu,
        Matrix.mul_one]
    rw [hc, Matrix.mul_zero, Matrix.zero_mul] at this
    exact kron_ne_zero _ _ this
  refine ⟨c, hc0, P', Q', ?_, ?_⟩
  · rw [onPair_eq_TS, TS_conjTranspose, pauliOp_eq_TS hq P, TS_mul hq, TS_mul hq, hc, TS_smul,
      pauliOp_eq_TS hq]
    congr 1
    have e1 : Function.update (Function.update P q₁ P') q₂ Q' q₁ = P' := by
      rw [Function.update_of_ne hq, Function.update_self]
    have e2 : Function.update (Function.update P q₁ P') q₂ Q' q₂ = Q' := by
      rw [Function.update_self]
    rw [e1, e2]
    apply TS_congr
    intro v h1 h2
    simp [Function.update_of_ne h1, Function.update_of_ne h2]
  · intro h1 h2
    rw [h1, h2, pmat_I, Matrix.one_kronecker_one, Matrix.mul_one, hUu'] at hc
    have ht := congrArg trace hc
    rw [Matrix.trace_smul, Matrix.trace_kronecker, trace_pmat, trace_pmat] at ht
    have h4 : trace (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 4 := by
      simp [Matrix.trace_one]; try norm_num
    rw [h4] at ht
    constructor
    · by_contra hne; rw [if_neg hne] at ht; simp at ht
    · by_contra hne; rw [if_neg hne] at ht; simp at ht

/-- the record and resets used by `unitaryAfter` -/
abbrev z0 : Record := fun _ => 0
abbrev y0 : V → Fin 2 := fun _ => 0

def WFg (g : Gate V) : Prop := g.IsCliffordUnitaryGate ∧ ∀ q₁ q₂ U, g = Gate.u2 q₁ q₂ U → q₁ ≠ q₂

theorem conj_gate (g : Gate V) (hg : WFg g) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      Gate.kraus z0 y0 g * pauliOp P * (Gate.kraus z0 y0 g)ᴴ = c • pauliOp Q ∧
      (∀ v, v ∉ g.support → Q v = P v) ∧
      ((∀ u ∈ g.support, P u = Pauli.I) → ∀ u ∈ g.support, Q u = Pauli.I) := by
  obtain ⟨hc, hw⟩ := hg
  cases g with
  | idle q =>
    refine ⟨1, one_ne_zero, P, ?_, fun v _ => rfl, fun h => h⟩
    simp [Gate.kraus]
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | u1 q U =>
    obtain ⟨c, hc0, Q₀, h1, h2⟩ := conj_onQubit q U hc P
    refine ⟨c, hc0, Function.update P q Q₀, h1, ?_, ?_⟩
    · intro v hv
      simp only [Gate.support, Finset.mem_singleton] at hv
      rw [Function.update_of_ne hv]
    · intro hP u hu
      simp only [Gate.support, Finset.mem_singleton] at hu hP
      subst hu
      rw [Function.update_self]
      exact h2 (hP u rfl)
  | u2 q₁ q₂ U =>
    have hq := hw q₁ q₂ U rfl
    obtain ⟨c, hc0, P', Q', h1, h2⟩ := conj_onPair hq U hc P
    refine ⟨c, hc0, _, h1, ?_, ?_⟩
    · intro v hv
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [Function.update_of_ne hv.2, Function.update_of_ne hv.1]
    · intro hP u hu
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hu hP
      obtain ⟨e1, e2⟩ := h2 (hP q₁ (Or.inl rfl)) (hP q₂ (Or.inr rfl))
      rcases hu with rfl | rfl
      · rw [Function.update_of_ne hq, Function.update_self, e1]
      · rw [Function.update_self, e2]

theorem conj_list (gs : List (Gate V)) (hg : ∀ g ∈ gs, WFg g)
    (hdisj : gs.Pairwise (fun g h => Disjoint g.support h.support)) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      (gs.map (Gate.kraus z0 y0)).prod * pauliOp P * ((gs.map (Gate.kraus z0 y0)).prod)ᴴ =
        c • pauliOp Q ∧
      (∀ v, (∀ g ∈ gs, v ∉ g.support) → Q v = P v) ∧
      (∀ g ∈ gs, (∀ u ∈ g.support, P u = Pauli.I) → ∀ u ∈ g.support, Q u = Pauli.I) := by
  induction gs with
  | nil =>
    refine ⟨1, one_ne_zero, P, by simp, fun v _ => rfl, fun g hg => absurd hg (by simp)⟩
  | cons g rest ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨cr, hcr, Qr, hr1, hr2, hr3⟩ :=
      ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) hdisj.2
    obtain ⟨cg, hcg, Q, hg1, hg2, hg3⟩ := conj_gate g (hg g (List.mem_cons_self ..)) Qr
    refine ⟨cr * cg, mul_ne_zero hcr hcg, Q, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
      calc Gate.kraus z0 y0 g * (rest.map (Gate.kraus z0 y0)).prod * pauliOp P *
            (((rest.map (Gate.kraus z0 y0)).prod)ᴴ * (Gate.kraus z0 y0 g)ᴴ)
          = Gate.kraus z0 y0 g * ((rest.map (Gate.kraus z0 y0)).prod * pauliOp P *
            ((rest.map (Gate.kraus z0 y0)).prod)ᴴ) * (Gate.kraus z0 y0 g)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = cr • (Gate.kraus z0 y0 g * pauliOp Qr * (Gate.kraus z0 y0 g)ᴴ) := by
            rw [hr1, Matrix.mul_smul, Matrix.smul_mul]
        _ = (cr * cg) • pauliOp Q := by rw [hg1, smul_smul]
    · intro v hv
      rw [hg2 v (hv g (List.mem_cons_self ..)), hr2 v (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))]
    · intro g' hg' hP u hu
      rcases List.mem_cons.mp hg' with rfl | hg''
      · apply hg3 _ u hu
        intro u' hu'
        rw [hr2 u' (fun h hh hu'h => Finset.disjoint_left.mp (hdisj.1 h hh) hu' hu'h)]
        exact hP u' hu'
      · have hu' : u ∉ g.support := fun hug =>
          Finset.disjoint_left.mp (hdisj.1 g' hg'') hug hu
        rw [hg2 u hu']
        exact hr3 g' hg'' hP u hu

theorem conj_layer (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (hg : ∀ g ∈ L, WFg g)
    (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      layerKraus L z0 y0 * pauliOp P * (layerKraus L z0 y0)ᴴ = c • pauliOp Q ∧
      ∀ v, Q v ≠ Pauli.I → ∃ g ∈ L, v ∈ g.support ∧ ∃ u ∈ g.support, P u ≠ Pauli.I := by
  obtain ⟨c, hc, Q, h1, h2, h3⟩ := conj_list L hg hL.1 P
  refine ⟨c, hc, Q, h1, ?_⟩
  intro v hv
  obtain ⟨g, hgL, hvg⟩ := hL.2 v
  refine ⟨g, hgL, hvg, ?_⟩
  by_contra hcon
  push_neg at hcon
  exact hv (h3 g hgL hcon v hvg)

/-! ## `conjPauli` and products of layers -/

theorem conjPauli_eq {U : Op V} {P Q : V → Pauli} {c : ℂ} (hc : c ≠ 0)
    (h : U * pauliOp P * Uᴴ = c • pauliOp Q) : conjPauli U P = Q := by
  have hex : ∃ Q : V → Pauli, ∃ c : ℂ, U * pauliOp P * Uᴴ = c • pauliOp Q := ⟨Q, c, h⟩
  unfold conjPauli
  rw [dif_pos hex]
  obtain ⟨c', hc'⟩ := hex.choose_spec
  exact (pauliOp_unique hc (h.symm.trans hc')).symm

/-- the product of the `j` layers after layer `s`, later layers to the left -/
noncomputable def Uprod (C : Circuit V) (s j : ℕ) : Op V :=
  ((List.range j).map fun i => layerKraus (C.layerAt (s + 1 + i)) z0 y0).reverse.prod

theorem Uprod_zero (C : Circuit V) (s : ℕ) : Uprod C s 0 = 1 := by simp [Uprod]

theorem Uprod_succ (C : Circuit V) (s j : ℕ) :
    Uprod C s (j + 1) = layerKraus (C.layerAt (s + 1 + j)) z0 y0 * Uprod C s j := by
  simp [Uprod, List.range_succ, List.map_append, List.reverse_append]

theorem filter_range (s n : ℕ) :
    (List.range (s + 1 + n)).filter (fun t => decide (s < t)) = (List.range n).map (fun i => s + 1 + i) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    rw [List.mem_range] at ht
    simp; omega
  | succ n ih =>
    rw [show s + 1 + (n + 1) = (s + 1 + n) + 1 by ring, List.range_succ, List.filter_append, ih,
      List.range_succ, List.map_append]
    simp; omega

theorem unitaryAfter_eq (C : Circuit V) (s k : ℕ) (hs : s + 1 + k = C.depth) :
    C.unitaryAfter s = Uprod C s k := by
  unfold Circuit.unitaryAfter Uprod
  rw [← hs, filter_range, List.map_map]
  rfl

noncomputable def iterConj (C : Circuit V) (s : ℕ) : ℕ → (V → Pauli) → (V → Pauli)
  | 0, P => P
  | j + 1, P => conjPauli (layerKraus (C.layerAt (s + 1 + j)) z0 y0) (iterConj C s j P)

theorem iterConj_spec (C : Circuit V) (s : ℕ) (P : V → Pauli) (j : ℕ)
    (hlay : ∀ i < j, Circuit.IsPartitionLayer (C.layerAt (s + 1 + i)) ∧
      ∀ g ∈ C.layerAt (s + 1 + i), WFg g) :
    ∃ c : ℂ, c ≠ 0 ∧ Uprod C s j * pauliOp P * (Uprod C s j)ᴴ = c • pauliOp (iterConj C s j P) := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by simp [Uprod_zero, iterConj]⟩
  | succ j ih =>
    obtain ⟨c, hc, h⟩ := ih (fun i hi => hlay i (by omega))
    obtain ⟨hL, hg⟩ := hlay j (by omega)
    obtain ⟨c', hc', Q, h1, _⟩ := conj_layer _ hL hg (iterConj C s j P)
    have hQ : iterConj C s (j + 1) P = Q := by
      simp only [iterConj]
      exact conjPauli_eq hc' h1
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    rw [hQ, Uprod_succ, Matrix.conjTranspose_mul]
    calc layerKraus (C.layerAt (s + 1 + j)) z0 y0 * Uprod C s j * pauliOp P *
          ((Uprod C s j)ᴴ * (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ)
        = layerKraus (C.layerAt (s + 1 + j)) z0 y0 * (Uprod C s j * pauliOp P * (Uprod C s j)ᴴ) *
          (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ := by simp only [Matrix.mul_assoc]
      _ = c • (layerKraus (C.layerAt (s + 1 + j)) z0 y0 * pauliOp (iterConj C s j P) *
          (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ) := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul]
      _ = (c * c') • pauliOp Q := by rw [h1, smul_smul]

/-! ## Local stochastic Pauli strings -/

def LSS {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → V → Pauli) (q : ℝ) : Prop :=
  Measurable X ∧ ∀ S : Finset V, μ {ω | ∀ v ∈ S, X ω v ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ S.card)

theorem lss_of_fault {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ} (F : Ω → Fault D V)
    (p : ℝ) (hF : IsLocalStochastic μ F p) (t : Fin D) : LSS μ (fun ω => F ω t) p := by
  refine ⟨(measurable_of_countable (fun G : Fault D V => G t)).comp hF.1, fun S => ?_⟩
  have h := hF.2 (S.image (fun v => (t, v)))
  rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)] at h
  refine le_trans (measure_mono ?_) h
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  intro w hw
  rw [Finset.mem_image] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hω v hv

theorem lss_to_string {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → V → Pauli) (q : ℝ)
    (h : LSS μ X q) : IsLocalStochasticString μ X q := by
  refine ⟨(measurable_of_countable (fun (P : V → Pauli) (_ : Fin 1) => P)).comp h.1, fun W => ?_⟩
  have hinj : Set.InjOn Prod.snd (W : Set (Fin 1 × V)) := by
    intro a _ b _ hab
    exact Prod.ext (Subsingleton.elim _ _) hab
  have h2 := h.2 (W.image Prod.snd)
  rw [Finset.card_image_of_injOn hinj] at h2
  refine le_trans (measure_mono ?_) h2
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  intro v hv
  rw [Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have := hω hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

theorem supp_card_le (g : Gate V) (hg : WFg g) : g.support.card ≤ 2 := by
  obtain ⟨hc, _⟩ := hg
  cases g with
  | idle q => simp [Gate.support]
  | u1 q U => simp [Gate.support]
  | u2 q₁ q₂ U => exact Finset.card_le_two
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])

theorem lss_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (hg : ∀ g ∈ L, WFg g)
    (X : Ω → V → Pauli) (q : ℝ) (hq : 0 ≤ q) (h : LSS μ X q) :
    LSS μ (fun ω => conjPauli (layerKraus L z0 y0) (X ω)) (Real.sqrt (2 * q)) := by
  refine ⟨(measurable_of_countable (conjPauli (layerKraus L z0 y0))).comp h.1, fun S => ?_⟩
  have lc : ∀ ω v, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I →
      ∃ g ∈ L, v ∈ g.support ∧ ∃ u ∈ g.support, X ω u ≠ Pauli.I := by
    intro ω v hv
    obtain ⟨c, hc, Q, h1, h2⟩ := conj_layer L hL hg (X ω)
    rw [conjPauli_eq hc h1] at hv
    exact h2 v hv
  by_cases hq2 : 1 < 2 * q
  · calc μ _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * q) ^ S.card) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply one_le_pow₀
          rw [Real.one_le_sqrt]; exact hq2.le
  push_neg at hq2
  have hdj : ∀ i j : Fin L.length, i ≠ j → Disjoint (L.get i).support (L.get j).support := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_iff_get.mp hL.1 i j hlt
    · exact (List.pairwise_iff_get.mp hL.1 j i hlt).symm
  set GS : Finset (Fin L.length) :=
    Finset.univ.filter (fun i => ∃ v ∈ S, v ∈ (L.get i).support) with hGS
  set Cs := GS.pi (fun i => (L.get i).support) with hCs
  let T : ((i : Fin L.length) → i ∈ GS → V) → Finset V := fun c =>
    GS.attach.image (fun ii => c ii.1 ii.2)
  have hTcard : ∀ c ∈ Cs, GS.card ≤ (T c).card := by
    intro c hc
    rw [← Finset.card_attach (s := GS)]
    apply le_of_eq
    symm
    apply Finset.card_image_of_injective
    intro ii jj hij
    by_contra hne
    have hne' : ii.1 ≠ jj.1 := fun h => hne (Subtype.ext h)
    have h1 := Finset.mem_pi.mp hc ii.1 ii.2
    have h2 := Finset.mem_pi.mp hc jj.1 jj.2
    simp only at hij
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdj _ _ hne') h1 h2
  have hEsub : {ω | ∀ v ∈ S, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I} ⊆
      ⋃ c ∈ Cs, {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} := by
    intro ω hω
    have hch : ∀ i (hi : i ∈ GS), ∃ u ∈ (L.get i).support, X ω u ≠ Pauli.I := by
      intro i hi
      simp only [hGS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨v, hvS, hvi⟩ := hi
      obtain ⟨g, hgL, hvg, u, hug, hu⟩ := lc ω v (hω v hvS)
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hgL
      have hij : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdj _ _ hne) hvg hvi
      subst hij
      exact ⟨u, hug, hu⟩
    choose c hc1 hc2 using hch
    rw [Set.mem_iUnion₂]
    refine ⟨c, Finset.mem_pi.mpr hc1, ?_⟩
    intro u hu
    simp only [T, Finset.mem_image, Finset.mem_attach, true_and] at hu
    obtain ⟨ii, rfl⟩ := hu
    exact hc2 ii.1 ii.2
  have hterm : ∀ c ∈ Cs, μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ GS.card) := by
    intro c hc
    calc μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ (T c).card) := h.2 (T c)
      _ ≤ ENNReal.ofReal (q ^ GS.card) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq (by linarith) (hTcard c hc))
  have hCscard : (Cs.card : ℝ) ≤ (2 : ℝ) ^ GS.card := by
    rw [hCs, Finset.card_pi]
    push_cast
    calc (∏ i ∈ GS, (((L.get i).support.card : ℕ) : ℝ)) ≤ ∏ _i ∈ GS, (2 : ℝ) :=
          Finset.prod_le_prod (fun i _ => by positivity)
            (fun i _ => by exact_mod_cast supp_card_le _ (hg _ (List.get_mem _ _)))
      _ = (2 : ℝ) ^ GS.card := by rw [Finset.prod_const]
  have hScard : S.card ≤ 2 * GS.card := by
    have hsub : S ⊆ GS.biUnion (fun i => (L.get i).support) := by
      intro v hv
      obtain ⟨g, hgL, hvg⟩ := hL.2 v
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hgL
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, hvg⟩
      simp only [hGS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hv, hvg⟩
    calc S.card ≤ (GS.biUnion (fun i => (L.get i).support)).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ GS, (L.get i).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ GS, 2 := Finset.sum_le_sum fun i _ => supp_card_le _ (hg _ (List.get_mem _ _))
      _ = 2 * GS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsq : 0 ≤ Real.sqrt (2 * q) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (2 * q) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hq2
  calc μ {ω | ∀ v ∈ S, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I}
      ≤ μ (⋃ c ∈ Cs, {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I}) := measure_mono hEsub
    _ ≤ ∑ c ∈ Cs, μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} := measure_biUnion_finset_le Cs _
    _ ≤ ∑ _c ∈ Cs, ENNReal.ofReal (q ^ GS.card) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Cs.card : ℝ) * q ^ GS.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * q) ^ GS.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hCscard (by positivity)
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * q) ^ S.card) := by
        apply ENNReal.ofReal_le_ofReal
        calc (2 * q) ^ GS.card = Real.sqrt (2 * q) ^ (2 * GS.card) := by
              rw [pow_mul, Real.sq_sqrt (by linarith)]
          _ ≤ Real.sqrt (2 * q) ^ S.card := pow_le_pow_of_le_one hsq hsq1 hScard

theorem iter_nonneg (p : ℝ) (hp : 0 ≤ p) (j : ℕ) : 0 ≤ (fun x : ℝ => Real.sqrt (2 * x))^[j] p := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact Real.sqrt_nonneg _

end CP

open CP in
/-- Claim 5.1.3 (proof of Lemma 5.1.2, arXiv:2604.05870v1, p. 40). -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsUnitaryClifford) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) (k : ℕ) (hk : k < C.depth) :
    IsLocalStochasticString μ
      (fun ω => conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩))
      ((fun x : ℝ => Real.sqrt (2 * x))^[k] p) := by
  have hs : C.depth - 1 - k + 1 + k = C.depth := by omega
  have hlay : ∀ i < k, Circuit.IsPartitionLayer (C.layerAt (C.depth - 1 - k + 1 + i)) ∧
      ∀ g ∈ C.layerAt (C.depth - 1 - k + 1 + i), WFg g := by
    intro i hi
    have ht : C.depth - 1 - k + 1 + i < C.depth := by omega
    obtain ⟨hwf, hcl⟩ := hC
    obtain ⟨h1, h2⟩ := hwf.1 _ ht
    refine ⟨h1, fun g hg => ⟨hcl _ g hg, ?_⟩⟩
    intro q₁ q₂ U hgU
    have := h2 g hg
    subst hgU
    exact this.1
  have key : ∀ ω, conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩) =
      iterConj C (C.depth - 1 - k) k (F ω ⟨C.depth - 1 - k, by omega⟩) := by
    intro ω
    rw [unitaryAfter_eq C _ k hs]
    obtain ⟨c, hc, h⟩ := iterConj_spec C (C.depth - 1 - k) (F ω ⟨C.depth - 1 - k, by omega⟩) k hlay
    exact conjPauli_eq hc h
  have hind : ∀ j ≤ k, LSS μ (fun ω => iterConj C (C.depth - 1 - k) j (F ω ⟨C.depth - 1 - k, by omega⟩))
      ((fun x : ℝ => Real.sqrt (2 * x))^[j] p) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact lss_of_fault μ F p hF ⟨C.depth - 1 - k, by omega⟩
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨hL, hg⟩ := hlay j (by omega)
      exact lss_step μ _ hL hg _ _ (iter_nonneg p hp0 j) h1
  have hfun : (fun ω => conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩)) =
      (fun ω => iterConj C (C.depth - 1 - k) k (F ω ⟨C.depth - 1 - k, by omega⟩)) := funext key
  rw [hfun]
  exact lss_to_string μ _ _ (hind k le_rfl)
