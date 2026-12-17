-- Prove2me | solution 1 for QNICNoGo.fact_2_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:09:16.890505+00:00
-- url     : https://prove2.me/submissions/6ffb053c-76fe-42b7-b011-66285ffa014a

import Definitions.hex_37.hex_03.Def_QNICNoGo_SKQES

set_option autoImplicit false

open scoped Matrix ComplexOrder

open QNICNoGo
open Matrix

/-- Product of two rank-one projectors. -/
private lemma proj_mul_proj' {τ : Type} [Fintype τ] (v w : τ → ℂ) :
    proj v * proj w = (star v ⬝ᵥ w) • vecMulVec v (star w) := by
  unfold proj
  rw [vecMulVec_mul_vecMulVec]
  ext i j
  simp [vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma proj_herm' {τ : Type} (v : τ → ℂ) : (proj v)ᴴ = proj v := by
  simp [proj]

section aux

variable {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]

private lemma U_star_U (Q : CanonQES K R M T) (n : ℕ) (k : K n) :
    (Q.U n k)ᴴ * Q.U n k = 1 := by
  have h := (Matrix.mem_unitaryGroup_iff').1 (Q.U_unitary n k)
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma projKR_mul (Q : CanonQES K R M T) (n : ℕ) (k : K n) (r r' : R n) :
    Q.projKR n k r * Q.projKR n k r' = if r = r' then Q.projKR n k r else 0 := by
  unfold CanonQES.projKR
  simp only [Matrix.kronecker]
  have hU := U_star_U Q n k
  set A := Q.U n k
  have e : ∀ X Y : Matrix (M n × T n) (M n × T n) ℂ,
      A * X * Aᴴ * (A * Y * Aᴴ) = A * (X * Y) * Aᴴ := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aᴴ A, hU, Matrix.one_mul]
  rw [e, ← Matrix.mul_kronecker_mul, Matrix.mul_one, proj_mul_proj', Q.ψ_orthonormal]
  split_ifs with h
  · subst h
    simp [proj]
  · simp

private lemma projK_mul_self (Q : CanonQES K R M T) (n : ℕ) (k : K n) :
    Q.projK n k * Q.projK n k = Q.projK n k := by
  unfold CanonQES.projK
  rw [Finset.sum_mul_sum]
  simp_rw [projKR_mul]
  simp

private lemma projK_herm (Q : CanonQES K R M T) (n : ℕ) (k : K n) :
    (Q.projK n k)ᴴ = Q.projK n k := by
  unfold CanonQES.projK CanonQES.projKR
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, proj_herm', Matrix.mul_assoc]

end aux

section blocks

variable {m c : Type} [Fintype m] [DecidableEq m] [Fintype c]

private lemma botProj_mul_emb (X : Matrix m m ℂ) :
    CanonQES.botProj m * CanonQES.embSome m X = 0 := by
  ext i j
  unfold CanonQES.botProj
  rcases i with _ | i
  · rw [single_mul_apply_same]
    rcases j with _ | j <;> simp [CanonQES.embSome, matOfLin]
  · rw [single_mul_apply_of_ne _ _ _ _ _ (by simp)]
    simp

private lemma emb_mul_botProj (X : Matrix m m ℂ) :
    CanonQES.embSome m X * CanonQES.botProj m = 0 := by
  ext i j
  unfold CanonQES.botProj
  rcases j with _ | j
  · rw [mul_single_apply_same]
    rcases i with _ | i <;> simp [CanonQES.embSome, matOfLin]
  · rw [mul_single_apply_of_ne _ _ _ _ _ (by simp)]
    simp

private lemma botProj_conj_rej (Y : Matrix c c ℂ) :
    CanonQES.botProj m * CanonQES.rejMap c m Y * CanonQES.botProj m = CanonQES.rejMap c m Y := by
  unfold CanonQES.botProj
  rw [Matrix.single_mul_mul_single]
  ext i j
  rcases i with _ | i <;> rcases j with _ | j <;>
    simp [CanonQES.rejMap, matOfLin]

private lemma botProj_mul_rej (Y : Matrix c c ℂ) :
    CanonQES.botProj m * CanonQES.rejMap c m Y = CanonQES.rejMap c m Y := by
  ext i j
  unfold CanonQES.botProj
  rcases i with _ | i
  · rw [single_mul_apply_same, one_mul]
  · rw [single_mul_apply_of_ne _ _ _ _ _ (by simp)]
    rcases j with _ | j <;> simp [CanonQES.rejMap, matOfLin]

private lemma rej_mul_botProj (Y : Matrix c c ℂ) :
    CanonQES.rejMap c m Y * CanonQES.botProj m = CanonQES.rejMap c m Y := by
  ext i j
  unfold CanonQES.botProj
  rcases j with _ | j
  · rw [mul_single_apply_same, mul_one]
  · rw [mul_single_apply_of_ne _ _ _ _ _ (by simp)]
    rcases i with _ | i <;> simp [CanonQES.rejMap, matOfLin]

end blocks

/-- **Fact 2.3** (p. 11). For a SKQES in canonical form,
`Π_⊥ Dec_k(ρ) Π_⊥ = Dec_k((1 − Π_k)ρ(1 − Π_k))` and `(1 − Π_⊥) Dec_k(ρ) (1 − Π_⊥) = Dec_k(Π_k ρ Π_k)`. -/
theorem solution {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
    [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
    [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]
    (Q : CanonQES K R M T) (n : ℕ) (k : K n) (ρ : Matrix (M n × T n) (M n × T n) ℂ) :
    CanonQES.botProj (M n) * Q.decK n k ρ * CanonQES.botProj (M n) =
        Q.decK n k ((1 - Q.projK n k) * ρ * (1 - Q.projK n k)) ∧
      (1 - CanonQES.botProj (M n)) * Q.decK n k ρ * (1 - CanonQES.botProj (M n)) =
        Q.decK n k (Q.projK n k * ρ * Q.projK n k) := by
  set P := Q.projK n k with hPdef
  have hPP : P * P = P := projK_mul_self Q n k
  have hPh : Pᴴ = P := projK_herm Q n k
  have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
  have h1P : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, hP1, sub_zero]
  have h1Ph : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPh]
  -- unfold the decryption map
  have hdec : ∀ X : Matrix (M n × T n) (M n × T n) ℂ, Q.decK n k X =
      CanonQES.embSome (M n) (ptr2 ((Q.U n k)ᴴ * (P * X * P) * Q.U n k)) +
        CanonQES.rejMap (M n × T n) (M n) ((1 - P) * X * (1 - P)) := by
    intro X
    simp only [CanonQES.decK, LinearMap.add_apply, LinearMap.comp_apply, conjL,
      LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_conjTranspose]
    rw [← hPdef, hPh, h1Ph]
  set Bot := CanonQES.botProj (M n)
  constructor
  · rw [hdec, hdec]
    have e1 : P * ((1 - P) * ρ * (1 - P)) * P = 0 := by
      rw [show P * ((1 - P) * ρ * (1 - P)) * P = P * (1 - P) * ρ * ((1 - P) * P) by
        simp only [Matrix.mul_assoc]]
      rw [hP1]; simp
    have e2 : (1 - P) * ((1 - P) * ρ * (1 - P)) * (1 - P) = (1 - P) * ρ * (1 - P) := by
      rw [show (1 - P) * ((1 - P) * ρ * (1 - P)) * (1 - P) =
          ((1 - P) * (1 - P)) * ρ * ((1 - P) * (1 - P)) by simp only [Matrix.mul_assoc]]
      rw [h11]
    rw [e1, e2, Matrix.mul_add, Matrix.add_mul]
    rw [botProj_mul_emb, Matrix.zero_mul, zero_add, botProj_conj_rej]
    simp
  · rw [hdec, hdec]
    have e1 : P * (P * ρ * P) * P = P * ρ * P := by
      rw [show P * (P * ρ * P) * P = (P * P) * ρ * (P * P) by simp only [Matrix.mul_assoc]]
      rw [hPP]
    have e2 : (1 - P) * (P * ρ * P) * (1 - P) = 0 := by
      rw [show (1 - P) * (P * ρ * P) * (1 - P) = ((1 - P) * P) * ρ * (P * (1 - P)) by
        simp only [Matrix.mul_assoc]]
      rw [h1P]; simp
    rw [e1, e2]
    have hrej0 : CanonQES.rejMap (M n × T n) (M n) (0 : Matrix (M n × T n) (M n × T n) ℂ) = 0 :=
      map_zero _
    rw [hrej0, add_zero]
    set E := CanonQES.embSome (M n) (ptr2 ((Q.U n k)ᴴ * (P * ρ * P) * Q.U n k))
    set Rj := CanonQES.rejMap (M n × T n) (M n) ((1 - P) * ρ * (1 - P))
    have hE1 : Bot * E = 0 := botProj_mul_emb _
    have hE2 : E * Bot = 0 := emb_mul_botProj _
    have hR1 : Bot * Rj = Rj := botProj_mul_rej _
    have hR2 : Rj * Bot = Rj := rej_mul_botProj _
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.add_mul,
      Matrix.mul_add, hE1, hE2, hR1, hR2, Matrix.mul_assoc]
    simp
