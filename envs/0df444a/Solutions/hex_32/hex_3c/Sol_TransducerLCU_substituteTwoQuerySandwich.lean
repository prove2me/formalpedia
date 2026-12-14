-- Prove2me | solution 1 for TransducerLCU.substituteTwoQuerySandwich
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:45:49.54064+00:00
-- url     : https://prove2.me/submissions/4f8769e1-1517-4f1a-a0ab-9a4a09413542

import Mathlib
import Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

namespace P2M_323cf904

lemma cc_mul {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (ctrl : Z → Bool) (A B : Matrix Y Y ℂ) :
    controlledCall false ctrl (A * B) =
      controlledCall false ctrl A * controlledCall false ctrl B := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  simp only [controlledCall, Matrix.mul_apply, Fintype.sum_prod_type, Bool.false_eq_true,
    if_false, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : z = z'
  · subst h
    cases ctrl z <;> simp [Matrix.one_apply]
  · simp [h]

lemma cc_one {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (ctrl : Z → Bool) :
    controlledCall false ctrl (1 : Matrix Y Y ℂ) = 1 := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  simp only [controlledCall, Bool.false_eq_true, if_false]
  by_cases h : z = z'
  · subst h
    cases ctrl z <;> simp [Matrix.one_apply, Prod.ext_iff]
  · simp [h, Prod.ext_iff]

lemma cc_conjTranspose {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (ctrl : Z → Bool) (M : Matrix Y Y ℂ) :
    (controlledCall false ctrl M)ᴴ = controlledCall false ctrl Mᴴ := by
  ext ⟨y, z⟩ ⟨y', z'⟩
  simp only [controlledCall, Bool.false_eq_true, if_false, Matrix.conjTranspose_apply]
  by_cases h : z = z'
  · subst h
    cases ctrl z <;> simp [Matrix.one_apply, eq_comm]
  · simp [h, Ne.symm h]

lemma cc_true {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (ctrl : Z → Bool) (M : Matrix Y Y ℂ) :
    controlledCall true ctrl M = controlledCall false ctrl Mᴴ := by
  ext p q
  simp [controlledCall]

section callOps

variable {W Y Z : Type} [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

lemma callOp_mul (e : W ≃ Y × Z) (ctrl : Z → Bool) (A B : Matrix Y Y ℂ) :
    callOp e false ctrl (A * B) = callOp e false ctrl A * callOp e false ctrl B := by
  simp only [callOp, cc_mul, Matrix.submatrix_mul_equiv]

lemma callOp_one (e : W ≃ Y × Z) (ctrl : Z → Bool) :
    callOp e false ctrl (1 : Matrix Y Y ℂ) = 1 := by
  simp only [callOp, cc_one, Matrix.submatrix_one_equiv]

lemma callOp_true (e : W ≃ Y × Z) (ctrl : Z → Bool) (M : Matrix Y Y ℂ) :
    callOp e true ctrl M = callOp e false ctrl Mᴴ := by
  simp only [callOp, cc_true]

lemma callOp_conjTranspose (e : W ≃ Y × Z) (ctrl : Z → Bool) (M : Matrix Y Y ℂ) :
    (callOp e false ctrl M)ᴴ = callOp e false ctrl Mᴴ := by
  simp only [callOp, Matrix.conjTranspose_submatrix, cc_conjTranspose]

lemma callOp_unitary (e : W ≃ Y × Z) (ctrl : Z → Bool) {M : Matrix Y Y ℂ}
    (hM : M ∈ unitaryGroup Y ℂ) : callOp e false ctrl M ∈ unitaryGroup W ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hM ⊢
  rw [Matrix.star_eq_conjTranspose] at hM ⊢
  rw [callOp_conjTranspose, ← callOp_mul, hM, callOp_one]

end callOps

lemma submatrix_unitary {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (e : n' ≃ n) :
    U.submatrix e e ∈ unitaryGroup n' ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose] at hU ⊢
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_equiv]

lemma conjT_unitary {n : Type} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) : Uᴴ ∈ unitaryGroup n ℂ := by
  have := Unitary.star_mem hU
  simpa [Matrix.star_eq_conjTranspose] using this

/-- `H × Fin n ≃ O × Fin (m * n)` after splitting `H ≃ O × Fin m`. -/
def nestEquiv {H O : Type} {m n : ℕ} (e₀ : H ≃ O × Fin m) : H × Fin n ≃ O × Fin (m * n) :=
  (Equiv.prodCongr e₀ (Equiv.refl (Fin n))).trans
    ((Equiv.prodAssoc O (Fin m) (Fin n)).trans (Equiv.prodCongr (Equiv.refl O) finProdFinEquiv))

/-- The combined control. -/
def nestCtrl {m n : ℕ} (ctrl : Fin n → Bool) (a : Fin m → Bool) (z : Fin (m * n)) : Bool :=
  a (finProdFinEquiv.symm z).1 && ctrl (finProdFinEquiv.symm z).2

lemma cc_nest {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O] {m n : ℕ}
    (ctrl : Fin n → Bool) (e₀ : H ≃ O × Fin m) (b : Bool) (a : Fin m → Bool)
    (Q : Matrix O O ℂ) :
    controlledCall false ctrl (callOp e₀ b a Q) =
      (controlledCall b (nestCtrl ctrl a) Q).submatrix (nestEquiv e₀) (nestEquiv e₀) := by
  ext ⟨h, z⟩ ⟨h', z'⟩
  have h1 : (h = h') ↔ (e₀ h = e₀ h') := e₀.injective.eq_iff.symm
  simp only [controlledCall, callOp, Matrix.submatrix_apply, nestEquiv, nestCtrl,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map,
    Equiv.refl_apply, Equiv.symm_apply_apply, Bool.false_eq_true, if_false, Matrix.one_apply, h1]
  generalize e₀ h = p
  generalize e₀ h' = p'
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hz : z = z'
  · subst hz
    by_cases hy : y = y'
    · subst hy
      cases ctrl z <;> cases a y <;> simp
    · cases ctrl z <;> cases a y <;> simp [hy]
  · simp [hz]

lemma callOp_nest {W H O : Type} [Fintype W] [DecidableEq W] [Fintype H] [DecidableEq H]
    [Fintype O] [DecidableEq O] {m n : ℕ}
    (e : W ≃ H × Fin n) (ctrl : Fin n → Bool) (e₀ : H ≃ O × Fin m) (b : Bool)
    (a : Fin m → Bool) (Q : Matrix O O ℂ) :
    callOp e false ctrl (callOp e₀ b a Q) =
      callOp (e.trans (nestEquiv e₀)) b (nestCtrl ctrl a) Q := by
  show (controlledCall false ctrl (callOp e₀ b a Q)).submatrix e e =
    (controlledCall b (nestCtrl ctrl a) Q).submatrix (e.trans (nestEquiv e₀))
      (e.trans (nestEquiv e₀))
  rw [cc_nest, Matrix.submatrix_submatrix]
  rfl


section trans

variable {O H W W' : Type} [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H]
  [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W'] {m : ℕ}

/-- Translation of one step of a circuit calling `T = G₂ C₁ G₁ C₀ G₀` into steps calling `Q`. -/
def transStep (φ : W ≃ W') (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
    (G₀ G₁ G₂ : Matrix H H ℂ) (hG₀ : G₀ ∈ unitaryGroup H ℂ) (hG₁ : G₁ ∈ unitaryGroup H ℂ)
    (hG₂ : G₂ ∈ unitaryGroup H ℂ) :
    Step Unit (fun _ => H) W → List (Step Unit (fun _ => O) W')
  | .gate U hU => [.gate (U.submatrix φ.symm φ.symm) (submatrix_unitary hU φ.symm)]
  | .call _ adj n e ctrl =>
    if adj then
      [.gate (callOp (φ.symm.trans e) false ctrl G₂ᴴ)
          (callOp_unitary _ _ (conjT_unitary hG₂)),
        .call () false (m * n) ((φ.symm.trans e).trans (nestEquiv e₁)) (nestCtrl ctrl a₁),
        .gate (callOp (φ.symm.trans e) false ctrl G₁ᴴ)
          (callOp_unitary _ _ (conjT_unitary hG₁)),
        .call () true (m * n) ((φ.symm.trans e).trans (nestEquiv e₀)) (nestCtrl ctrl a₀),
        .gate (callOp (φ.symm.trans e) false ctrl G₀ᴴ)
          (callOp_unitary _ _ (conjT_unitary hG₀))]
    else
      [.gate (callOp (φ.symm.trans e) false ctrl G₀) (callOp_unitary _ _ hG₀),
        .call () false (m * n) ((φ.symm.trans e).trans (nestEquiv e₀)) (nestCtrl ctrl a₀),
        .gate (callOp (φ.symm.trans e) false ctrl G₁) (callOp_unitary _ _ hG₁),
        .call () true (m * n) ((φ.symm.trans e).trans (nestEquiv e₁)) (nestCtrl ctrl a₁),
        .gate (callOp (φ.symm.trans e) false ctrl G₂) (callOp_unitary _ _ hG₂)]

lemma countP_transStep (φ : W ≃ W') (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
    (G₀ G₁ G₂ : Matrix H H ℂ) (hG₀ : G₀ ∈ unitaryGroup H ℂ) (hG₁ : G₁ ∈ unitaryGroup H ℂ)
    (hG₂ : G₂ ∈ unitaryGroup H ℂ) (l : List (Step Unit (fun _ => H) W)) :
    (l.flatMap (transStep φ e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂)).countP OracleCircuit.Step.isCall
      = 2 * l.countP OracleCircuit.Step.isCall := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_cons]
    cases s with
    | gate U hU => simp [transStep, OracleCircuit.Step.isCall]
    | call i adj n e ctrl =>
      cases adj <;> simp [transStep, OracleCircuit.Step.isCall, List.countP_cons] <;> omega

lemma call_expand (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
    (G₀ G₁ G₂ : Matrix H H ℂ) (Q : Matrix O O ℂ) {n : ℕ} (e : W' ≃ H × Fin n)
    (ctrl : Fin n → Bool) :
    callOp e false ctrl (G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀) =
      callOp e false ctrl G₂ * callOp (e.trans (nestEquiv e₁)) true (nestCtrl ctrl a₁) Q *
        callOp e false ctrl G₁ * callOp (e.trans (nestEquiv e₀)) false (nestCtrl ctrl a₀) Q *
        callOp e false ctrl G₀ := by
  simp only [callOp_mul, callOp_nest]

lemma call_expand_adj (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
    (G₀ G₁ G₂ : Matrix H H ℂ) (Q : Matrix O O ℂ) {n : ℕ} (e : W' ≃ H × Fin n)
    (ctrl : Fin n → Bool) :
    callOp e true ctrl (G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀) =
      callOp e false ctrl G₀ᴴ * callOp (e.trans (nestEquiv e₀)) true (nestCtrl ctrl a₀) Q *
        callOp e false ctrl G₁ᴴ * callOp (e.trans (nestEquiv e₁)) false (nestCtrl ctrl a₁) Q *
        callOp e false ctrl G₂ᴴ := by
  have h0 : (callOp e₀ false a₀ Q)ᴴ = callOp e₀ true a₀ Q := by
    rw [callOp_conjTranspose, callOp_true]
  have h1 : (callOp e₁ true a₁ Q)ᴴ = callOp e₁ false a₁ Q := by
    rw [callOp_true, callOp_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [callOp_true]
  simp only [Matrix.conjTranspose_mul, h0, h1, callOp_mul, callOp_nest, mul_assoc]

lemma foldl_transStep (φ : W ≃ W') (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
    (G₀ G₁ G₂ : Matrix H H ℂ) (hG₀ : G₀ ∈ unitaryGroup H ℂ) (hG₁ : G₁ ∈ unitaryGroup H ℂ)
    (hG₂ : G₂ ∈ unitaryGroup H ℂ) (Q : Matrix O O ℂ) (s : Step Unit (fun _ => H) W)
    (A : Matrix W W ℂ) :
    (transStep φ e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂ s).foldl
        (fun acc s => OracleCircuit.stepMatrix (fun _ => Q) s * acc) (A.submatrix φ.symm φ.symm)
      = (OracleCircuit.stepMatrix
          (fun _ => G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀) s * A).submatrix
          φ.symm φ.symm := by
  cases s with
  | gate U hU =>
    simp only [transStep, List.foldl_cons, List.foldl_nil, OracleCircuit.stepMatrix]
    rw [Matrix.submatrix_mul_equiv]
  | call i adj n e ctrl =>
    have key : ∀ M : Matrix H H ℂ, ∀ b : Bool,
        (callOp e b ctrl M * A).submatrix φ.symm φ.symm =
          callOp (φ.symm.trans e) b ctrl M * A.submatrix φ.symm φ.symm := by
      intro M b
      rw [← Matrix.submatrix_mul_equiv _ _ _ φ.symm]
      congr 1
    cases adj
    · simp only [transStep, List.foldl_cons, List.foldl_nil, OracleCircuit.stepMatrix,
        Bool.false_eq_true, if_false]
      rw [key, call_expand]
      simp only [mul_assoc]
    · simp only [transStep, List.foldl_cons, List.foldl_nil, OracleCircuit.stepMatrix, if_true]
      rw [key, call_expand_adj]
      simp only [mul_assoc]

lemma foldl_flatMap_transStep (φ : W ≃ W') (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
    (G₀ G₁ G₂ : Matrix H H ℂ) (hG₀ : G₀ ∈ unitaryGroup H ℂ) (hG₁ : G₁ ∈ unitaryGroup H ℂ)
    (hG₂ : G₂ ∈ unitaryGroup H ℂ) (Q : Matrix O O ℂ) (l : List (Step Unit (fun _ => H) W))
    (A : Matrix W W ℂ) :
    (l.flatMap (transStep φ e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂)).foldl
        (fun acc s => OracleCircuit.stepMatrix (fun _ => Q) s * acc) (A.submatrix φ.symm φ.symm)
      = (l.foldl (fun acc s => OracleCircuit.stepMatrix
          (fun _ => G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀) s * acc) A).submatrix
          φ.symm φ.symm := by
  induction l generalizing A with
  | nil => simp
  | cons s l ih =>
    rw [List.flatMap_cons, List.foldl_append, foldl_transStep, ih]
    rfl

end trans

/-- The register identification `Fin (N+1) × (Fin (k+1) × Sys) ≃ Fin (N (k+1) + k + 1) × Sys`. -/
def phi (N k : ℕ) (Sys : Type) :
    Fin (N + 1) × (Fin (k + 1) × Sys) ≃ Fin (N * (k + 1) + k + 1) × Sys :=
  (Equiv.prodAssoc (Fin (N + 1)) (Fin (k + 1)) Sys).symm.trans
    (Equiv.prodCongr (finProdFinEquiv.trans (finCongr (by ring))) (Equiv.refl Sys))

lemma phi_symm_zero (N k : ℕ) (Sys : Type) (s : Sys) :
    (phi N k Sys).symm (0, s) = (0, (0, s)) := by
  rw [Equiv.symm_apply_eq]
  simp only [phi, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
    Prod.map, Equiv.refl_apply, Prod.mk.injEq, and_true]
  ext
  simp

end P2M_323cf904

open P2M_323cf904 in
theorem solution
    (Sys O : Type) [Fintype Sys] [DecidableEq Sys] [Fintype O] [DecidableEq O]
    (k t m : ℕ) :
    let X := Fin (k + 1) × Sys
    let H := X ⊕ Fin t
    ∀ (e₀ e₁ : H ≃ O × Fin m) (a₀ a₁ : Fin m → Bool)
      (G₀ G₁ G₂ : Matrix H H ℂ),
      G₀ ∈ Matrix.unitaryGroup _ ℂ → G₁ ∈ Matrix.unitaryGroup _ ℂ →
      G₂ ∈ Matrix.unitaryGroup _ ℂ →
      ∀ (circ : OracleCircuit Unit (fun _ => H) X),
        ∃ out : OracleCircuit Unit (fun _ => O) Sys,
          out.queryCount ≤ 2 * circ.queryCount ∧
          ∀ (Q : Matrix O O ℂ) (V : Matrix X X ℂ),
            Q ∈ Matrix.unitaryGroup O ℂ →
            let T := G₂ * callOp e₁ true a₁ Q * G₁ * callOp e₀ false a₀ Q * G₀
            circ.IsBlockEncodingAt (fun _ => T) 1 0 V →
            out.IsBlockEncodingAt (fun _ => Q) 1 0 (blockOf V 0) := by
  intro X H e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂ circ
  let φ := phi circ.nAnc k Sys
  refine ⟨⟨circ.nAnc * (k + 1) + k,
    circ.steps.flatMap (transStep φ e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂)⟩, ?_, ?_⟩
  · show (circ.steps.flatMap _).countP _ ≤ 2 * circ.steps.countP _
    rw [countP_transStep]
  · intro Q V hQ T hBE
    have heval : OracleCircuit.eval
        (⟨circ.nAnc * (k + 1) + k,
          circ.steps.flatMap (transStep φ e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂)⟩ :
          OracleCircuit Unit (fun _ => O) Sys) (fun _ => Q) =
        (circ.eval (fun _ => T)).submatrix φ.symm φ.symm := by
      unfold OracleCircuit.eval
      have h1 : (1 : Matrix (Fin (circ.nAnc * (k + 1) + k + 1) × Sys)
          (Fin (circ.nAnc * (k + 1) + k + 1) × Sys) ℂ) =
          (1 : Matrix (Fin (circ.nAnc + 1) × X) (Fin (circ.nAnc + 1) × X) ℂ).submatrix
            φ.symm φ.symm := (Matrix.submatrix_one_equiv φ.symm).symm
      rw [h1, foldl_flatMap_transStep]
    obtain ⟨hU, -, hnorm⟩ := hBE
    have hV : V = blockOf (circ.eval (fun _ => T)) 0 := by
      have := norm_le_zero_iff.mp hnorm
      rw [sub_eq_zero] at this
      simpa using this
    refine ⟨?_, zero_le_one, ?_⟩
    · rw [heval]
      exact submatrix_unitary hU φ.symm
    · have hb : blockOf V 0 = (1 : ℂ) • blockOf (OracleCircuit.eval
          (⟨circ.nAnc * (k + 1) + k,
            circ.steps.flatMap (transStep φ e₀ e₁ a₀ a₁ G₀ G₁ G₂ hG₀ hG₁ hG₂)⟩ :
            OracleCircuit Unit (fun _ => O) Sys) (fun _ => Q)) 0 := by
        rw [heval, one_smul, hV]
        ext i j
        simp only [blockOf, Matrix.submatrix_apply]
        rw [phi_symm_zero, phi_symm_zero]
      simp only [Complex.ofReal_one]
      rw [hb, sub_self, norm_zero]
