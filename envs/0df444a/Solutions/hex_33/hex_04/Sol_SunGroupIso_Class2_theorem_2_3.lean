-- Prove2me | solution 1 for SunGroupIso.Class2.theorem_2_3
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T16:17:29.40657+00:00
-- url     : https://prove2.me/submissions/fba5b0c1-32a1-4d21-ae25-7ed29bb5a2b0

import Mathlib
import Definitions.hex_08.hex_69.Def_HMBinPacking_OutputsWithin
import Definitions.hex_90.hex_16.Def_SunGroupIso_Class2_Tensor

set_option autoImplicit false

open scoped Classical commutatorElement

namespace TMLenAux

open Turing

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}

/-- Number of push/pop nodes of a statement (an upper bound on the stack-length change). -/
def sz : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => sz q + 1
  | .peek _ _ q => sz q
  | .pop _ _ q => sz q + 1
  | .load _ q => sz q
  | .branch _ q₁ q₂ => sz q₁ + sz q₂
  | .goto _ => 0
  | .halt => 0

theorem stepAux_len (q : TM2.Stmt Γ Λ σ) : ∀ (v : σ) (S : ∀ k, List (Γ k)) (k : K),
    ((TM2.stepAux q v S).stk k).length ≤ (S k).length + sz q ∧
    (S k).length ≤ ((TM2.stepAux q v S).stk k).length + sz q := by
  induction q with
  | push k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, sz]
    obtain ⟨h1, h2⟩ := ih v (Function.update S k' (f v :: S k')) k
    have h3 : (Function.update S k' (f v :: S k') k).length ≤ (S k).length + 1 ∧
        (S k).length ≤ (Function.update S k' (f v :: S k') k).length := by
      by_cases h : k = k'
      · subst h; simp
      · rw [Function.update_of_ne h]; simp
    omega
  | peek k' f q ih => intro v S k; simp only [TM2.stepAux, sz]; exact ih _ S k
  | pop k' f q ih =>
    intro v S k
    simp only [TM2.stepAux, sz]
    obtain ⟨h1, h2⟩ := ih (f v (S k').head?) (Function.update S k' (S k').tail) k
    have h3 : (Function.update S k' (S k').tail k).length ≤ (S k).length ∧
        (S k).length ≤ (Function.update S k' (S k').tail k).length + 1 := by
      by_cases h : k = k'
      · subst h; simp; omega
      · rw [Function.update_of_ne h]; simp
    omega
  | load a q ih => intro v S k; simp only [TM2.stepAux, sz]; exact ih _ S k
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, sz]
    cases f v
    · simp only [cond_false]; have := ih₂ v S k; omega
    · simp only [cond_true]; have := ih₁ v S k; omega
  | goto f => intro v S k; simp [TM2.stepAux, sz]
  | halt => intro v S k; simp [TM2.stepAux, sz]

theorem step_len (tm : FinTM2) :
    ∀ (c c' : tm.Cfg), tm.step c = some c' → ∀ k,
      (c'.stk k).length ≤ (c.stk k).length + (@Finset.univ _ tm.ΛFin).sum (fun l => sz (tm.m l)) ∧
      (c.stk k).length ≤ (c'.stk k).length + (@Finset.univ _ tm.ΛFin).sum (fun l => sz (tm.m l)) := by
  let _ := tm.ΛFin
  rintro ⟨l, v, S⟩ c' h k
  cases l with
  | none => simp [FinTM2.step, TM2.step] at h
  | some l =>
    simp only [FinTM2.step, TM2.step] at h
    have h' : TM2.stepAux (tm.m l) v S = c' := Option.some.inj h
    subst h'
    have hle : sz (tm.m l) ≤ ∑ l', sz (tm.m l') :=
      Finset.single_le_sum (f := fun l' => sz (tm.m l')) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have := stepAux_len (tm.m l) v S k
    dsimp only
    constructor <;> omega

theorem iter_none (tm : FinTM2) (n : ℕ) : (flip bind tm.step)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

theorem iter_len (tm : FinTM2) (B : ℕ)
    (hB : ∀ c c' : tm.Cfg, tm.step c = some c' → ∀ k,
      (c'.stk k).length ≤ (c.stk k).length + B ∧ (c.stk k).length ≤ (c'.stk k).length + B) :
    ∀ (n : ℕ) (c c' : tm.Cfg), (flip bind tm.step)^[n] (some c) = some c' → ∀ k,
      (c'.stk k).length ≤ (c.stk k).length + n * B ∧ (c.stk k).length ≤ (c'.stk k).length + n * B := by
  intro n
  induction n with
  | zero => intro c c' h k; simp at h; subst h; simp
  | succ n ih =>
    intro c c' h k
    rw [Function.iterate_succ_apply] at h
    change (flip bind tm.step)^[n] (tm.step c) = some c' at h
    cases hc : tm.step c with
    | none => rw [hc, iter_none] at h; exact absurd h (by simp)
    | some c₁ =>
      rw [hc] at h
      have h1 := hB c c₁ hc k
      have h2 := ih c₁ c' h k
      have e : (n + 1) * B = n * B + B := by ring
      rw [e]
      generalize n * B = X at *
      omega

theorem initList_len (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    ((initList tm s).stk tm.k₀).length = s.length := by
  simp [initList]

theorem haltList_len (tm : FinTM2) (s : List (tm.Γ tm.k₁)) (k : tm.K) :
    ((haltList tm s).stk k).length ≤ s.length := by
  simp only [haltList]
  split_ifs with h
  · subst h; simp
  · simp

theorem outputs_len (M : Turing.TM2ComputableAux Bool Bool) : ∃ B : ℕ, ∀ (inp out : List Bool) (t : ℕ),
    HMBinPacking.OutputsWithin M inp out t → inp.length ≤ out.length + t * B := by
  refine ⟨(@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l)), ?_⟩
  rintro inp out t ⟨h⟩
  have hev := h.evals_in_steps
  have hst := h.steps_le_m
  simp only [Option.map_some] at hev
  have hiter := (iter_len M.tm _ (step_len M.tm) h.steps _ _ hev M.tm.k₀).2
  rw [initList_len, List.length_map] at hiter
  have hh := haltList_len M.tm (out.map M.outputAlphabet.symm) M.tm.k₀
  rw [List.length_map] at hh
  have hm : h.steps * (@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l)) ≤
      t * (@Finset.univ _ M.tm.ΛFin).sum (fun l => sz (M.tm.m l)) := Nat.mul_le_mul_right _ hst
  omega

end TMLenAux

open SunGroupIso.Class2

open ExponomialAssortment.FPTAS (encodeNat)
open GroupIsoPoly (encPair cayley)

theorem solution : ¬ (∃ M : Turing.TM2ComputableAux Bool Bool, ∃ C : ℕ,
      ∀ (p τ n m : ℕ), p.Prime → 0 < τ →
      ∀ T T' : Fin n → Fin n → Fin m → ZMod (p ^ τ),
        IsAltTensor T → IsAltTensor T' → NondegenerateTensor T → NondegenerateTensor T' → cT p T = cT p T' →
        let c : ℝ := cT p T
        let K : ℕ := ppow p (C * c ^ ((17 : ℝ) / 9) * Real.log p ^ ((8 : ℝ) / 9))
        let w : ℕ := ⌊(C : ℝ) * τ ^ 2 * c ^ ((4 : ℝ) / 9) * Real.log p ^ 2⌋₊
        let inp : List Bool := encHeader p τ n m ++ encTensor T ++ encTensor T'
        ∃ L : List (Σ d : ℕ, GL (Fin n) (ZMod (p ^ τ)) × GL (Fin n) (ZMod (p ^ τ)) ×
            GL (Fin m) (ZMod (p ^ τ)) × GL (Fin m) (ZMod (p ^ τ)) ×
            Matrix (Fin d) (Fin n) (ZMod (p ^ τ)) × Matrix (Fin d) (Fin n) (ZMod (p ^ τ))),
          L.length ≤ K ∧
          (∀ (d : ℕ) (U U' : GL (Fin n) (ZMod (p ^ τ))) (W W' : GL (Fin m) (ZMod (p ^ τ))) (P P' : Matrix (Fin d) (Fin n) (ZMod (p ^ τ))), ⟨d, U, U', W, W', P, P'⟩ ∈ L →
            d ≤ cT p T ^ 2 ∧
            IsRestrictedInstance w (actT (U : Matrix _ _ _) U W T) (actT (U' : Matrix _ _ _) U' W' T') P) ∧
          (∀ (X : GL (Fin n) (ZMod (p ^ τ))) (Y : GL (Fin m) (ZMod (p ^ τ))),
            actT (X : Matrix _ _ _) X Y T = T' →
            ∃ (d : ℕ) (U U' : GL (Fin n) (ZMod (p ^ τ))) (W W' : GL (Fin m) (ZMod (p ^ τ))) (P P' : Matrix (Fin d) (Fin n) (ZMod (p ^ τ))), ⟨d, U, U', W, W', P, P'⟩ ∈ L ∧
              IsRestrictedSolution (actT (U : Matrix _ _ _) U W T) (actT (U' : Matrix _ _ _) U' W' T')
                P P' (U' * X * U⁻¹) (W' * Y * W⁻¹)) ∧
          HMBinPacking.OutputsWithin M inp
            (encList (fun x => encodeNat x.1 ++ encMat x.2.1.val ++ encMat x.2.2.1.val ++
              encMat x.2.2.2.1.val ++ encMat x.2.2.2.2.1.val ++ encMat x.2.2.2.2.2.1 ++
              encMat x.2.2.2.2.2.2) L)
            (K)) := by
  rintro ⟨M, C, H⟩
  obtain ⟨B, hB⟩ := TMLenAux.outputs_len M
  have hτpos : 0 < 2 ^ (B + 5) := by positivity
  let T : Fin 0 → Fin 0 → Fin 0 → ZMod (2 ^ (2 ^ (B + 5))) := fun _ _ _ => 0
  have halt : IsAltTensor T := ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hnd : NondegenerateTensor T := ⟨fun _ _ i => i.elim0, fun _ _ j => j.elim0⟩
  have h := H 2 (2 ^ (B + 5)) 0 0 Nat.prime_two hτpos T T halt halt hnd hnd rfl
  obtain ⟨L, hlen, hinst, hsol, hout⟩ := h
  -- the complex parameter of the empty tensor is `0`
  have hcT : cT 2 T = 0 := by
    unfold cT
    have h1 : (Set.range (NT T)).ncard = 1 := by
      rw [Set.ncard_eq_one]
      exact ⟨NT T 0, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, rfl⟩, fun x _ => funext fun i => i.elim0⟩⟩
    have h2 : (Set.range (MT T)).ncard = 1 := by
      rw [Set.ncard_eq_one]
      exact ⟨MT T 0, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨0, rfl⟩, fun x _ => funext fun i => i.elim0⟩⟩
    rw [h1, h2, Nat.log_one_right]
  -- hence the time bound is `K = ⌈2 ^ 0⌉ = 1`
  have hK : ppow 2 ((C : ℝ) * ((cT 2 T : ℕ) : ℝ) ^ ((17 : ℝ) / 9) *
      Real.log ((2 : ℕ) : ℝ) ^ ((8 : ℝ) / 9)) = 1 := by
    rw [hcT, Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul]
    simp [ppow]
  have hlen1 : L.length ≤ 1 := hlen.trans_eq hK
  have hrun := hB _ _ _ hout
  rw [hK, one_mul] at hrun
  -- `X = Y = 1` is an isomorphism, so `L` is nonempty
  obtain ⟨d, U, U', W, W', P, P', hmem, -⟩ := hsol 1 1 (funext fun i => i.elim0)
  rcases L with _ | ⟨a, _ | ⟨b, L⟩⟩
  · simp at hmem
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
    have ha1 := (hinst a1 a2 a3 a4 a5 a6 a7 (List.mem_singleton_self _)).1
    rw [hcT] at ha1
    obtain rfl : a1 = 0 := by simpa using ha1
    simp [encList, encMat, encHeader, encTensor, encodeNat, Nat.size_eq_bits_len, Nat.size_pow] at hrun
    omega
  · simp at hlen1
