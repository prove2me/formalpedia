-- Prove2me | solution 1 for DepthOneCSS.eq_18
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:14:41.806942+00:00
-- url     : https://prove2.me/submissions/9a523c57-cded-4092-9b05-6d7a920356ff

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

open Finset Matrix Complex DepthOneCSS

private theorem fixed_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : CSSCode ι) (v : Vec ι) :
    v ∈ codeSpace C ↔
      (∀ a ∈ C.SX, ∀ x, v (x - a) = v x) ∧
      (∀ b ∈ C.SZ, ∀ x, (-1 : ℂ) ^ (b ⬝ᵥ x).val * v x = v x) := by
  classical
  have hx (a : BVec ι) (x : BVec ι) : (pauliX a *ᵥ v) x = v (x - a) := by
    simp [Matrix.mulVec, dotProduct, pauliX, ite_mul, eq_comm (a := x), ← eq_sub_iff_add_eq]
  have hz (b : BVec ι) (x : BVec ι) : (pauliZ b *ᵥ v) x =
      (-1 : ℂ) ^ (b ⬝ᵥ x).val * v x := by
    simp [Matrix.mulVec, dotProduct, pauliZ, Matrix.diagonal_apply, ite_mul]
  simp only [codeSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Matrix.mulVecLin_apply, LinearMap.id_apply, sub_eq_zero,
    funext_iff, hx, hz]

section
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
private theorem join_split (x : BVec (σ ⊕ κ)) :
    joinVec (seedPart x) (kernelPart x) = x := by
  funext i
  cases i <;> rfl

omit [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ] in
private theorem join_sub (s a : BVec σ) (u b : BVec κ) :
    joinVec s u - joinVec a b = joinVec (s - a) (u - b) := by
  funext i
  cases i <;> rfl

omit [DecidableEq σ] [DecidableEq κ] in
private theorem left_diag (φ : BVec σ → ℝ) :
    (onLeft (diagPhase φ) : Op (σ ⊕ κ)) =
      Matrix.diagonal (fun x => Complex.exp ((φ (seedPart x) : ℂ) * I)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [onLeft, diagPhase]
    rfl
  · simp only [onLeft, diagPhase, Matrix.of_apply, Matrix.diagonal_apply, if_neg h]
    split_ifs with hk hs
    · exact (h ((join_split x).symm.trans (by
        rw [show seedPart x = seedPart y from hs, show kernelPart x = kernelPart y from hk,
          join_split]))).elim
    · rfl
    · rfl

private theorem left_diag_apply (φ : BVec σ → ℝ) (v : Vec (σ ⊕ κ)) (x : BVec (σ ⊕ κ)) :
    (onLeft (diagPhase φ) *ᵥ v) x = Complex.exp ((φ (seedPart x) : ℂ) * I) * v x := by
  rw [left_diag]
  simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

private theorem phase_mulVec_apply (φ : BVec σ → ℝ) (v : Vec σ) (x : BVec σ) :
    (diagPhase φ *ᵥ v) x = Complex.exp ((φ x : ℂ) * I) * v x := by
  simp [diagPhase, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

private theorem preservation (S : CSSCode σ) (K : CSSCode κ) (φ : BVec σ → ℝ)
    (hkeep : PreservesCode S (diagPhase φ)) (v : Vec (σ ⊕ κ))
    (hv : v ∈ codeSpace (S.prod K)) : onLeft (diagPhase φ) *ᵥ v ∈ codeSpace (S.prod K) := by
  have hv' := (fixed_iff _ _).mp hv
  have hs (u : BVec κ) : (fun s => v (joinVec s u)) ∈ codeSpace S := by
    refine (fixed_iff _ _).mpr ⟨?_, ?_⟩
    · intro a ha s
      have hmem : joinVec a (0 : BVec κ) ∈ (S.prod K).SX := ⟨ha, K.SX.zero_mem⟩
      simpa only [join_sub, sub_zero] using hv'.1 _ hmem (joinVec s u)
    · intro b hb s
      have hmem : joinVec b (0 : BVec κ) ∈ (S.prod K).SZ := ⟨hb, K.SZ.zero_mem⟩
      simpa [dotProduct, Fintype.sum_sum_type, joinVec] using hv'.2 _ hmem (joinVec s u)
  refine (fixed_iff _ _).mpr ⟨?_, ?_⟩
  · intro a ha x
    have ha' : seedPart a ∈ S.SX ∧ kernelPart a ∈ K.SX := ha
    have hmem : joinVec (0 : BVec σ) (kernelPart a) ∈ (S.prod K).SX :=
      ⟨S.SX.zero_mem, ha'.2⟩
    have hK := hv'.1 _ hmem (joinVec (seedPart x) (kernelPart x))
    rw [join_sub, sub_zero] at hK
    have hS := (fixed_iff _ _).mp (hkeep _ (hs (kernelPart x - kernelPart a)))
    have he := hS.1 _ ha'.1 (seedPart x)
    let u := kernelPart x - kernelPart a
    change (diagPhase φ *ᵥ (fun s => v (joinVec s u))) (seedPart x - seedPart a) =
      (diagPhase φ *ᵥ (fun s => v (joinVec s u))) (seedPart x) at he
    rw [phase_mulVec_apply, phase_mulVec_apply] at he
    dsimp only [u] at he
    simp only [left_diag_apply]
    rw [← join_split x, ← join_split a, join_sub]
    change Complex.exp ((φ (seedPart x - seedPart a) : ℂ) * I) *
        v (joinVec (seedPart x - seedPart a) (kernelPart x - kernelPart a)) =
      Complex.exp ((φ (seedPart x) : ℂ) * I) * v (joinVec (seedPart x) (kernelPart x))
    rw [he, hK]
  · intro b hb x
    simp only [left_diag_apply]
    rw [mul_left_comm, hv'.2 b hb x]

omit [Fintype σ] [DecidableEq σ] [DecidableEq κ] in
private theorem u_parities (M : Matrix σ κ (ZMod 2)) (x : BVec (σ ⊕ κ)) :
    parities M (uMap M x) = seedPart x := by
  have h (a : ZMod 2) : a + a = 0 := by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  funext i
  change (seedPart x i + (M *ᵥ kernelPart x) i) + (M *ᵥ kernelPart x) i = seedPart x i
  rw [add_assoc, h, add_zero]

private theorem intertwine (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2))
    (φ : BVec σ → ℝ) : parityLayer M φ * opW M N = opW M N * onLeft (diagPhase φ) := by
  classical
  have hW : opW M N = permOp (uMap M ∘ vMap N) := by
    ext x y
    simp [opW, opU, opV, permOp, Matrix.mul_apply, mul_ite]
  rw [hW, left_diag]
  ext x y
  rw [parityLayer, diagPhase, diagonal_mul, mul_diagonal]
  by_cases h : x = uMap M (vMap N y)
  · subst x
    simp [permOp, u_parities]
    rfl
  · simp [permOp, h]

end

theorem solution {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    (S : CSSCode σ) (K : CSSCode κ) (hS : S.IsValid) (hK : K.IsValid)
    (M : Matrix σ κ (ZMod 2)) (N : Matrix κ σ (ZMod 2)) (φ : BVec σ → ℝ) :
    parityLayer M φ * opW M N = opW M N * onLeft (diagPhase φ) ∧
    (PreservesCode S (diagPhase φ) →
      (∀ ψ ∈ coupledSpace S K M N, parityLayer M φ *ᵥ ψ ∈ coupledSpace S K M N) ∧
      ∀ ψ ∈ codeSpace S, ∀ χ ∈ codeSpace K,
        parityLayer M φ *ᵥ (opW M N *ᵥ tensorVec ψ χ) =
          opW M N *ᵥ tensorVec (diagPhase φ *ᵥ ψ) χ) := by
  have h := intertwine M N φ
  refine ⟨h, fun hkeep => ⟨?_, ?_⟩⟩
  · intro ψ hψ
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hψ
    refine Submodule.mem_map.mpr ⟨_, preservation S K φ hkeep v hv, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  · intro ψ _ χ _
    rw [Matrix.mulVec_mulVec, h, ← Matrix.mulVec_mulVec]
    congr 1
    funext x
    rw [left_diag_apply]
    change Complex.exp ((φ (seedPart x) : ℂ) * I) * (ψ (seedPart x) * χ (kernelPart x)) =
      (diagPhase φ *ᵥ ψ) (seedPart x) * χ (kernelPart x)
    rw [phase_mulVec_apply, mul_assoc]
