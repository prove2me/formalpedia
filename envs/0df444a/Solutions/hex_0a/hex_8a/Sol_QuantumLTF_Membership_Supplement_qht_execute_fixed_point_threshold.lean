-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_execute_fixed_point_threshold
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T12:56:38.962579+00:00
-- url     : https://prove2.me/submissions/03e763df-5a27-4775-be52-a9664e4fc68c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace
import Theorems.hex_2c.hex_3f.Thm_QuantumLTF_Membership_Supplement_qht_portable_threshold_trace_length
import Theorems.hex_d6.hex_56.Thm_QuantumLTF_Membership_Supplement_qht_portable_threshold_trace_values
import Theorems.hex_ba.hex_df.Thm_QuantumLTF_Membership_Supplement_qht_portable_threshold_trace_guards

open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic

set_option linter.all false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096



set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

theorem Operation.fits_of_inputs (op : Operation) (u : ℕ → ℤ) (m H : ℕ)
    (hH : H*H+2*H+1 < 2^m) (hDom : op.domain u)
    (hSize : ∀ a ∈ op.inputs u, a.natAbs ≤ H) : op.fits m u := by
  cases op with
  | constant a =>
    exact (hSize a (by simp [Operation.inputs])).trans_lt (by omega)
  | neg a => trivial
  | add a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    change (u a).natAbs+(u b).natAbs < 2^m
    omega
  | mul a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    exact (Nat.mul_le_mul ha hb).trans_lt (by omega)
  | div a b =>
    have ha := hSize (u a) (by simp [Operation.inputs])
    have hb := hSize (u b) (by simp [Operation.inputs])
    exact ⟨hDom,by omega,by omega⟩
  | sqrt a => exact hDom
  | select a b c => trivial

theorem safe_of_prefix_inputs (m H : ℕ) (u : ℕ → ℤ) (code : List Instruction)
    (hH : H*H+2*H+1 < 2^m)
    (hTrace : ∀ i : Fin code.length,
      let regs := run u (code.take i.val)
      (code.get i).op.domain regs ∧ ∀ a ∈ (code.get i).op.inputs regs, a.natAbs ≤ H) :
    safe m u code := by
  induction code generalizing u with
  | nil => trivial
  | cons op code ih =>
    refine ⟨?_,ih (op.step u) ?_⟩
    · have h := hTrace ⟨0,by simp⟩
      exact op.op.fits_of_inputs u m H hH h.1 h.2
    · intro i
      exact hTrace ⟨i.val+1,by simpa using Nat.succ_lt_succ i.isLt⟩

theorem power_word_margin (p : ℕ) : (2^p:ℕ)*(2^p)+2*2^p+1 < 2^((p+2)*2) := by
  have H : 1 ≤ (2^p:ℕ) := one_le_pow₀ (by decide)
  have G : 1 ≤ (2^p:ℕ)*(2^p:ℕ) := Nat.mul_pos H H
  rw [pow_mul,pow_add]
  norm_num
  nlinarith [Nat.mul_le_mul_left (2^p:ℕ) H]

end Section5Verified.HermiteArithmetic


set_option autoImplicit false

namespace Section5Verified.HermiteArithmetic

private theorem linear_le_pow_two (q : ℕ) : q+1 ≤ 2^q := by
  induction q with
  | zero => decide
  | succ q ih => rw [pow_succ]; omega

/-- A fixed polynomial bound on all live words can be absorbed into an affine
word width when the fixed-point precision and Taylor length are affine. -/
theorem affine_trace_word_width (A B F M e : ℕ) :
    ∃ W : ℕ, ∀ q p n : ℕ, p ≤ A*q+B → n ≤ F*(q+1) →
      ∃ r : ℕ, 3 ≤ r ∧ q ≤ r*2 ∧ p ≤ r*2 ∧ r*2+1 ≤ W*(q+1) ∧
        ∀ H : ℕ, H ≤ M*((2^p)*(2^q)*(n+1))^e →
          H*H+2*H+1 < 2^(r*2) := by
  let W := 2*(M+e*(A+B+F+3)+A+B+5)+1
  refine ⟨W,?_⟩
  intro q p n hp hn
  let P := M+e*(p+2*q+F+1)
  let r := P+p+q+3
  have Hq := linear_le_pow_two q
  have HF := linear_le_pow_two F
  have HM := linear_le_pow_two M
  refine ⟨r,by unfold r; omega,by unfold r; omega,by unfold r; omega,?_,?_⟩
  · have H : p ≤ (A+B)*(q+1) := by
      have E : A*q+B ≤ (A+B)*(q+1) := by nlinarith
      exact hp.trans E
    have Hₘ := Nat.mul_le_mul_right (q+1) (show M ≤ M by omega)
    have H' := Nat.mul_le_mul_left e H
    have q₀ : 0 ≤ q := Nat.zero_le _
    dsimp [r,P,W]
    nlinarith [Nat.zero_le (F*q),Nat.zero_le (e*q)]
  · intro H hi
    have hN : n+1 ≤ 2^(F+1+q) := by
      calc
        _ ≤ F*(q+1)+1 := by omega
        _ ≤ (F+1)*(q+1) := by nlinarith
        _ ≤ 2^F*2^q := Nat.mul_le_mul HF Hq
        _ ≤ _ := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    have hProduct : (2^p)*(2^q)*(n+1) ≤ 2^(p+2*q+F+1) := by
      calc
        _ ≤ (2^p)*(2^q)*2^(F+1+q) := Nat.mul_le_mul_left _ hN
        _ = _ := by
          rw [← pow_add,← pow_add]
          congr 1
          omega
    have hP : H ≤ 2^P := calc
      _ ≤ M*((2^p)*(2^q)*(n+1))^e := hi
      _ ≤ 2^M*(2^(p+2*q+F+1))^e :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hProduct _)
      _ = _ := by
        unfold P
        rw [← pow_mul,← pow_add, Nat.mul_comm e]
    have hMargin := power_word_margin P
    have H2 : H*H+2*H+1 ≤ (2^P:ℕ)*(2^P)+2*2^P+1 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hP hP) (Nat.mul_le_mul_left _ hP)) _
    exact (H2.trans_lt hMargin).trans_le (Nat.pow_le_pow_right (by decide) (by unfold r; omega))

end Section5Verified.HermiteArithmetic


open Section5Verified.HermiteArithmetic

set_option autoImplicit false
set_option linter.all false

namespace HermiteArithmeticTrace

def PrefixBound (H : ℕ) (u : ℕ → ℤ) (code : List Instruction) : Prop :=
  ∀ i : Fin code.length,
    let v := run u (code.take i.val)
    (code.get i).op.domain v ∧ ∀ a ∈ (code.get i).op.inputs v, a.natAbs ≤ H

theorem affine_safe_trace {X : ℕ → ℕ → ℕ → Type} (A B F H e M : ℕ)
    (T : ∀ q p n r : ℕ, 3 ≤ r → List Instruction × ℕ)
    (legal : ∀ q p n : ℕ, Prop) (input : ∀ q p n : ℕ, X q p n → ℕ → ℤ)
    (target : ∀ q p n : ℕ, X q p n → ℤ)
    (hLength : ∀ q p n r hr, n ≤ F*(q+1) → (T q p n r hr).1.length ≤ M*(q+1))
    (hRun : ∀ q p n r hr, legal q p n → ∀ x : X q p n,
      PrefixBound (H*(2^p*2^q*(n+1))^e) (input q p n x) (T q p n r hr).1 ∧
        run (input q p n x) (T q p n r hr).1 (T q p n r hr).2 = target q p n x) :
    ∃ W : ℕ, ∀ q p n, legal q p n → p ≤ A*q+B → n ≤ F*(q+1) →
      ∃ (r : ℕ) (code : List Instruction) (out : ℕ),
        3 ≤ r ∧ q ≤ r*2 ∧ p ≤ r*2 ∧ r*2+1 ≤ W*(q+1) ∧ code.length ≤ M*(q+1) ∧
          ∀ x : X q p n, safe (r*2) (input q p n x) code ∧
            run (input q p n x) code out = target q p n x := by
  obtain ⟨W,hWidth⟩ := affine_trace_word_width A B F H e
  refine ⟨W,?_⟩
  intro q p n hl hp hn
  obtain ⟨r,hr,hqr,hpr,hWr,hGuard⟩ := hWidth q p n hp hn
  refine ⟨r,(T q p n r hr).1,(T q p n r hr).2,hr,hqr,hpr,hWr,hLength q p n r hr hn,?_⟩
  intro x
  obtain ⟨hBounds,hOutput⟩ := hRun q p n r hr hl x
  exact ⟨safe_of_prefix_inputs _ _ _ _ (hGuard _ le_rfl) hBounds,hOutput⟩

end HermiteArithmeticTrace


open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.all false

namespace HermiteArithmeticTrace

private noncomputable def traceProgram (K : ℕ) (γ : ℝ) (q p n r : ℕ) (hr : 3 ≤ r) :
    List Instruction × ℕ :=
  let T := trace r K q p hr (constants q p n K γ)
  (T.2.code,T.1)

attribute [local irreducible] trace

theorem executable_trace_of_prefix_bounds (K A B F : ℕ) (γ : ℝ)
    (hTrace : ∃ H e : ℕ, ∀ q p n r : ℕ, ∀ (hr : 3 ≤ r),
      4 ≤ q → 8 ≤ n → 2 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
      ∀ k (z : Qubits q) (coins : Qubits p), k+1 ≤ 2^(q-4) →
        let C := constants q p n K γ
        let code := (trace r K q p hr C).2.code
        let u := initial k z coins
        (∀ i : Fin code.length,
          let v := run u (code.take i.val)
          (code.get i).op.domain v ∧
            ∀ a ∈ (code.get i).op.inputs v, a.natAbs ≤ H*((2^p)*(2^q)*(n+1))^e) ∧
        run u code (trace r K q p hr C).1 =
          if threshold K q p C k (bitsValue z) ≤ bitsValue coins then 1 else 0) :
    ∃ (W M : ℕ), ∀ q p n : ℕ, 4 ≤ q → 8 ≤ n → 2 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
      p ≤ A*q+B → n ≤ F*(q+1) →
      ∃ (r : ℕ) (code : List Instruction) (out : ℕ),
        3 ≤ r ∧ q ≤ r*2 ∧ p ≤ r*2 ∧ r*2+1 ≤ W*(q+1) ∧ code.length ≤ M*(q+1) ∧
        ∀ (k : ℕ) (z : Qubits q) (coins : Qubits p), k+1 ≤ 2^(q-4) →
          let u := initial k z coins
          safe (r*2) u code ∧ run u code out =
            if threshold K q p (constants q p n K γ) k (bitsValue z) ≤ bitsValue coins then 1 else 0 := by
  obtain ⟨H,e,h⟩ := hTrace
  let M := 277+5*K*(K+1)+4*(K+1)+16*F
  let X (q p _n : ℕ) := {k : ℕ // k+1 ≤ 2^(q-4)} × Qubits q × Qubits p
  let legal (q p n : ℕ) := 4 ≤ q ∧ 8 ≤ n ∧ 2 ≤ p ∧ (scale p:ℝ)⁻¹ ≤ 1/100
  let u : ∀ q p n, X q p n → ℕ → ℤ :=
    fun _ _ _ x => initial x.1.val x.2.1 x.2.2
  let goal : ∀ q p n, X q p n → ℤ := fun q p n x =>
    if threshold K q p (constants q p n K γ) x.1.val (bitsValue x.2.1) ≤ bitsValue x.2.2
    then 1 else 0
  have hLength : ∀ q p n r hr, n ≤ F*(q+1) →
      (traceProgram K γ q p n r hr).1.length ≤ M*(q+1) := by
    intro q p n r hr hn
    exact QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_length r K q p n F γ hr hn
  have hRun : ∀ q p n r hr, legal q p n → ∀ x : X q p n,
      PrefixBound (H*(2^p*2^q*(n+1))^e) (u q p n x) (traceProgram K γ q p n r hr).1 ∧
        run (u q p n x) (traceProgram K γ q p n r hr).1 (traceProgram K γ q p n r hr).2 =
          goal q p n x := by
    intro q p n r hr hl x
    exact h q p n r hr hl.1 hl.2.1 hl.2.2.1 hl.2.2.2 x.1.val x.2.1 x.2.2 x.1.property
  obtain ⟨W,hW⟩ := affine_safe_trace A B F H e M (traceProgram K γ) legal u goal hLength hRun
  refine ⟨W,M,?_⟩
  intro q p n hq hn hp hε hP hN
  obtain ⟨r,code,out,hr,hqr,hpr,hWr,hLen,hResult⟩ := hW q p n ⟨hq,hn,hp,hε⟩ hP hN
  refine ⟨r,code,out,hr,hqr,hpr,hWr,hLen,?_⟩
  intro k z coins hk
  exact hResult (⟨k,hk⟩,z,coins)

end HermiteArithmeticTrace

open HermiteArithmeticTrace QuantumLTF.Membership.Supplement
attribute [local irreducible] trace

theorem solution :
    ∀ (K A B F : ℕ) (γ : ℝ), 0 < γ →
      ∃ (W M : ℕ), ∀ q p n : ℕ, 4 ≤ q → 8 ≤ n → 2 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
        p ≤ A*q+B → n ≤ F*(q+1) →
        ∃ (r : ℕ) (code : List Instruction) (out : ℕ),
          3 ≤ r ∧ q ≤ r*2 ∧ p ≤ r*2 ∧ r*2+1 ≤ W*(q+1) ∧ code.length ≤ M*(q+1) ∧
          ∀ (k : ℕ) (z : Qubits q) (coins : Qubits p), k+1 ≤ 2^(q-4) →
            let u := initial k z coins
            safe (r*2) u code ∧ run u code out =
              if threshold K q p (constants q p n K γ) k (bitsValue z) ≤ bitsValue coins then 1 else 0 := by
  intro K A B F γ hγ
  obtain ⟨H,e,hBound⟩ := qht_portable_threshold_trace_guards K γ hγ
  have hExact := qht_portable_threshold_trace_values K γ hγ
  refine executable_trace_of_prefix_bounds K A B F γ ⟨H,e,?_⟩
  intro q p n r hr hq hn hp hε k z coins hk
  exact ⟨hBound q p n r hr hq hn hp hε k z coins hk,
    hExact q p n r hr hq hn hp hε k z coins hk⟩
