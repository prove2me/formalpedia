-- Prove2me | solution 1 for GlobalTheory.UnipLevi.commutator_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T06:07:01.049848+00:00
-- url     : https://prove2.me/submissions/a001c0d0-5119-4430-90d6-2790578a2d70

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Theorems.hex_4b.hex_24.Thm_GlobalTheory_UnipLevi_adjG_add
import Theorems.hex_c2.hex_21.Thm_GlobalTheory_UnipLevi_adjG_mul
import Theorems.hex_77.hex_5e.Thm_GlobalTheory_UnipLevi_adjG_one
import Theorems.hex_13.hex_2f.Thm_GlobalTheory_UnipLevi_adjG_smul
import Theorems.hex_89.hex_8b.Thm_GlobalTheory_UnipLevi_adjG_sub
import Theorems.hex_ce.hex_47.Thm_GlobalTheory_UnipLevi_adjG_zero
import Theorems.hex_a7.hex_f7.Thm_GlobalTheory_UnipLevi_ct_ct
import Theorems.hex_51.hex_c9.Thm_GlobalTheory_UnipLevi_mul_eq_zero_of_proj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
theorem solution {n r k : ℕ} (s : R →+* R) (hs : ∀ x, s (s x) = x) (t h : R) (ht : (3:R) * t = 1) (hst : s t = t)
    (hh : (2:R) * h = 1)
    (c c' : Matrix (Fin n) (Fin r) R) (b : Matrix (Fin n) (Fin k) R) (K : Matrix (Fin k) (Fin n) R)
    (G Gi : Matrix (Fin n) (Fin n) R) (hG1 : G * Gi = 1) (hG2 : Gi * G = 1) (hGh : cT s G = G)
    (hcc : cT s c * G * c = 0) (hcc' : cT s c * G * c' = 1) (hc'c' : cT s c' * G * c' = 0)
    (hres : 1 - c * (cT s c' * G) - c' * (cT s c * G) = b * K)
    (A : Matrix (Fin n) (Fin n) R) (hAc : A * c = (2:R) • c) (hAb : A * b = b) (hAc' : (2:R) • (A * c') = c')
    (ν : Matrix (Fin n) (Fin n) R) (y : Matrix (Fin r) (Fin k) R) (hνc : ν * c = 0) (hcν : cT s c * G * ν = 0)
    (hνb : ν * b = c * y) (hun : cT s (1 + ν) * G * (1 + ν) = G) :
    ∃ (M Mi Ai : Matrix (Fin n) (Fin n) R) (Z : Matrix (Fin r) (Fin n) R),
      M * Mi = 1 ∧ Mi * M = 1 ∧ A * Ai = 1 ∧ cT s M * G * M = G ∧ (M - 1) * c = 0 ∧
      cT s c * G * (M - 1) = 0 ∧
      (∀ x : Fin n → R, (cT s c * G) *ᵥ x = 0 → (M - 1) *ᵥ x = c *ᵥ (Z *ᵥ x)) ∧ A * M * Ai * Mi = 1 + ν := by
  classical
  have hc'c : cT s c' * G * c = 1 := by
    have : cT s (cT s c * G * c') = cT s c' * G * c := by
      rw [_root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hGh, ct_ct s hs, Matrix.mul_assoc]
    rw [← this, hcc', _root_.Formalism.UG.cT_one]
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin n) (Fin n) R, p = c * (cT s c' * G) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin n) (Fin n) R, u = c' * (cT s c * G) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Matrix (Fin n) (Fin n) R, q = 1 - p - u := ⟨_, rfl⟩
  have hqb : q = b * K := by rw [hq, hp, hu, hres]
  have hsum : p + q + u = 1 := by rw [hq]; abel
  have mulp : ∀ W : Matrix (Fin n) (Fin n) R, W * p = W * c * (cT s c' * G) := fun W => by
    rw [hp, Matrix.mul_assoc]
  have mulu : ∀ W : Matrix (Fin n) (Fin n) R, W * u = W * c' * (cT s c * G) := fun W => by
    rw [hu, Matrix.mul_assoc]
  have pc : p * c = c := by rw [hp, Matrix.mul_assoc, hc'c, Matrix.mul_one]
  have uc : u * c = 0 := by rw [hu, Matrix.mul_assoc, hcc, Matrix.mul_zero]
  have pc' : p * c' = 0 := by rw [hp, Matrix.mul_assoc, hc'c', Matrix.mul_zero]
  have uc' : u * c' = c' := by rw [hu, Matrix.mul_assoc, hcc', Matrix.mul_one]
  have pp : p * p = p := by rw [mulp, pc, hp]
  have up : u * p = 0 := by rw [mulp, uc, Matrix.zero_mul]
  have pu : p * u = 0 := by rw [mulu, pc', Matrix.zero_mul]
  have uu : u * u = u := by rw [mulu, uc', hu]
  have qp : q * p = 0 := by rw [hq, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, pp, up, sub_self, sub_zero]
  have qu : q * u = 0 := by rw [hq, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, pu, uu, sub_zero, sub_self]
  have pq : p * q = 0 := by rw [hq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, pp, pu, sub_self, sub_zero]
  have uq : u * q = 0 := by rw [hq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, up, uu, sub_zero, sub_self]
  have qq : q * q = q := by
    calc q * q = q * (1 - p - u) := by rw [← hq]
      _ = q := by rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, qp, qu, sub_zero, sub_zero]
  have qc : q * c = 0 := by rw [hq, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, pc, uc, sub_self, sub_zero]
  have cGp : cT s c * G * p = 0 := by rw [hp, ← Matrix.mul_assoc, hcc, Matrix.zero_mul]
  have cGq : cT s c * G * q = 0 := by
    rw [hq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, cGp, hu, ← Matrix.mul_assoc, hcc', Matrix.one_mul, sub_zero,
      sub_self]

  have Ap : A * p = (2:R) • p := by rw [hp, ← Matrix.mul_assoc, hAc, Matrix.smul_mul]
  have Ac' : A * c' = h • c' := by
    have := congrArg (fun W => h • W) hAc'
    simp only [smul_smul] at this
    rwa [mul_comm h 2, hh, one_smul] at this
  have Au : A * u = h • u := by rw [hu, ← Matrix.mul_assoc, Ac', Matrix.smul_mul]
  have Aq : A * q = q := by rw [hqb, ← Matrix.mul_assoc, hAb]
  obtain ⟨Ai, hAi⟩ : ∃ Ai : Matrix (Fin n) (Fin n) R, Ai = h • p + q + (2:R) • u := ⟨_, rfl⟩
  have AAi : A * Ai = 1 := by
    rw [hAi, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Ap, Aq, Au, smul_smul, smul_smul,
      mul_comm h 2, hh, one_smul, one_smul, hsum]
  have qAi : q * Ai = q := by
    rw [hAi, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, qp, qq, qu, smul_zero, smul_zero,
      zero_add, add_zero]
  have uAi : u * Ai = (2:R) • u := by
    rw [hAi, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, up, uq, uu, smul_zero, zero_add,
      zero_add]

  have νp : ν * p = 0 := by rw [mulp, hνc, Matrix.zero_mul]
  have uν : u * ν = 0 := by rw [hu, Matrix.mul_assoc, hcν, Matrix.mul_zero]
  have νq : p * ν * q = ν * q := by
    have e : ν * q = c * (y * K) := by rw [hqb, ← Matrix.mul_assoc, hνb, Matrix.mul_assoc]
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, pc]
  have qνq : q * ν * q = 0 := by
    rw [Matrix.mul_assoc, ← νq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qp, Matrix.zero_mul, Matrix.zero_mul]
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin n) (Fin n) R, X = p * ν * q := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin n) (Fin n) R, S = p * ν * u := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) R, Y = q * ν * u := ⟨_, rfl⟩
  have νu : ν * u = S + Y := by
    calc ν * u = (p + q + u) * ν * u := by rw [hsum, Matrix.one_mul]
      _ = S + Y := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, uν, Matrix.zero_mul, add_zero, hS, hY]
  have hνd : ν = X + S + Y := by
    calc ν = ν * (p + q + u) := by rw [hsum, Matrix.mul_one]
      _ = X + S + Y := by rw [Matrix.mul_add, Matrix.mul_add, νp, zero_add, νu, hX, νq, add_assoc]
  have Xq : X = X * q := by rw [hX, Matrix.mul_assoc (p * ν), qq]
  have pX : X = p * X := by rw [hX, ← Matrix.mul_assoc p (p * ν), ← Matrix.mul_assoc p p, pp]
  have Su : S = S * u := by rw [hS, Matrix.mul_assoc (p * ν), uu]
  have pS : S = p * S := by rw [hS, ← Matrix.mul_assoc p (p * ν), ← Matrix.mul_assoc p p, pp]
  have Yu : Y = Y * u := by rw [hY, Matrix.mul_assoc (q * ν), uu]
  have qY : Y = q * Y := by rw [hY, ← Matrix.mul_assoc q (q * ν), ← Matrix.mul_assoc q q, qq]

  have hadj := adjG_mul s G Gi hG1
  obtain ⟨N, hN0⟩ : ∃ N : Matrix (Fin n) (Fin n) R, N = adjG s G Gi ν := ⟨_, rfl⟩
  have stp : adjG s G Gi p = u := by
    unfold adjG
    rw [hp, hu, _root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hGh, ct_ct s hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gi G, hG2, Matrix.one_mul]
  have stu : adjG s G Gi u = p := by
    unfold adjG
    rw [hp, hu, _root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hGh, ct_ct s hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gi G, hG2, Matrix.one_mul]
  have stq : adjG s G Gi q = q := by
    rw [hq, adjG_sub, adjG_sub, adjG_one s G Gi hG2, stp, stu]; abel
  have h1 : (1 + N) * (1 + ν) = 1 := by
    have e : adjG s G Gi (1 + ν) * (1 + ν) = 1 := by
      unfold adjG
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT s (1 + ν)), hun, hG2]
    rwa [adjG_add, adjG_one s G Gi hG2, ← hN0] at e
  have hN : N + ν + N * ν = 0 := by
    have e : (1 + N) * (1 + ν) = 1 + (N + ν + N * ν) := by noncomm_ring
    rw [e] at h1
    exact add_eq_left.mp h1
  have Np : N * p = 0 := by
    have e := hadj u ν
    rw [uν, adjG_zero, stu, ← hN0] at e
    exact e.symm
  have qNq : q * N * q = 0 := by
    have e := hadj (q * ν) q
    rw [qνq, adjG_zero, stq, hadj, stq, ← hN0] at e
    rw [Matrix.mul_assoc]; exact e.symm
  have stX : adjG s G Gi X = q * (N * u) := by rw [hX, hadj, hadj, stq, stp, ← hN0]
  have stY : adjG s G Gi Y = p * (N * q) := by rw [hY, hadj, hadj, stu, stq, ← hN0]
  have stS : adjG s G Gi S = p * (N * u) := by rw [hS, hadj, hadj, stu, stp, ← hN0]
  have E1 : p * N * q = -X := by
    have e : p * (N + ν + N * ν) * q = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]
    have e3 : p * (N * ν) * q = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← νq, ← Matrix.mul_assoc N, ← Matrix.mul_assoc N, Np,
        Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e3, add_zero, ← hX] at e
    exact eq_neg_of_add_eq_zero_left e
  have E2 : q * (N * u) = -Y := by
    have e : q * (N + ν + N * ν) * u = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]
    have e3 : q * (N * ν) * u = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, νu, hS, hY, Matrix.mul_add, Matrix.mul_add]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc q N p, Np, qNq]
      simp
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e3, add_zero, ← hY, Matrix.mul_assoc q N] at e
    exact eq_neg_of_add_eq_zero_left e
  have E3 : p * (N * u) = X * Y - S := by
    have e : p * (N + ν + N * ν) * u = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]
    have e3 : p * (N * ν) * u = -(X * Y) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, νu, hS, hY, Matrix.mul_add, Matrix.mul_add]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc p N p, Np, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add, E1, ← Xq,
        Matrix.neg_mul, Matrix.neg_mul]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e3, ← hS, Matrix.mul_assoc p N] at e
    calc p * (N * u) = (p * (N * u) + S + -(X * Y)) + (X * Y - S) := by abel
      _ = X * Y - S := by rw [e, zero_add]

  have z : ∀ {a b : Matrix (Fin n) (Fin n) R}, a * b = 0 → ∀ W, a * (b * W) = 0 := fun h W => by
    rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  have XX : X * X = 0 := mul_eq_zero_of_proj Xq pX qp
  have XS : X * S = 0 := mul_eq_zero_of_proj Xq pS qp
  have YX : Y * X = 0 := mul_eq_zero_of_proj Yu pX up
  have YY : Y * Y = 0 := mul_eq_zero_of_proj Yu qY uq
  have YS : Y * S = 0 := mul_eq_zero_of_proj Yu pS up
  have SX : S * X = 0 := mul_eq_zero_of_proj Su pX up
  have SY : S * Y = 0 := mul_eq_zero_of_proj Su qY uq
  have SS : S * S = 0 := mul_eq_zero_of_proj Su pS up
  have AX : A * X = (2:R) • X := by rw [pX, ← Matrix.mul_assoc, Ap, Matrix.smul_mul]
  have AY : A * Y = Y := by rw [qY, ← Matrix.mul_assoc, Aq]
  have AS : A * S = (2:R) • S := by rw [pS, ← Matrix.mul_assoc, Ap, Matrix.smul_mul]
  have XAi : X * Ai = X := by rw [Xq, Matrix.mul_assoc, qAi]
  have YAi : Y * Ai = (2:R) • Y := by rw [Yu, Matrix.mul_assoc, uAi, Matrix.mul_smul]
  have SAi : S * Ai = (2:R) • S := by rw [Su, Matrix.mul_assoc, uAi, Matrix.mul_smul]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) R, M = 1 + X + Y + t • (S + X * Y) := ⟨_, rfl⟩
  obtain ⟨Mi, hMi⟩ : ∃ Mi : Matrix (Fin n) (Fin n) R, Mi = 1 - X - Y + X * Y - t • (S + X * Y) := ⟨_, rfl⟩
  have hM1 : M - 1 = X + Y + t • (S + X * Y) := by rw [hM]; abel
  refine ⟨M, Mi, Ai, cT s c' * G * ν * q, ?_, ?_, AAi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM, hMi]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX, z XS,
      z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
    module
  · rw [hM, hMi]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX, z XS,
      z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
    module
  · have hsM : adjG s G Gi M = 1 - Y - X + t • (X * Y - S + X * Y) := by
      rw [hM, adjG_add, adjG_add, adjG_add, adjG_one s G Gi hG2, adjG_smul, adjG_add, hadj X Y, stX, stY, stS, hst, ← Matrix.mul_assoc p N q, E1,
        E2, E3, neg_mul_neg]
      abel
    have e : adjG s G Gi M * M = 1 := by
      rw [hsM, hM]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX,
        z XS, z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
      linear_combination (norm := module) ht • (X * Y)
    calc cT s M * G * M = G * (adjG s G Gi M * M) := by
          unfold adjG; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G Gi, hG1, Matrix.one_mul]
      _ = G := by rw [e, Matrix.mul_one]
  · have Xc : X * c = 0 := by rw [Xq, Matrix.mul_assoc, qc, Matrix.mul_zero]
    have Yc : Y * c = 0 := by rw [Yu, Matrix.mul_assoc, uc, Matrix.mul_zero]
    have Sc : S * c = 0 := by rw [Su, Matrix.mul_assoc, uc, Matrix.mul_zero]
    rw [hM1]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Xc, Yc, Sc, Matrix.mul_zero, smul_zero, add_zero]
  · have cGX : cT s c * G * X = 0 := by rw [pX, ← Matrix.mul_assoc, cGp, Matrix.zero_mul]
    have cGY : cT s c * G * Y = 0 := by rw [qY, ← Matrix.mul_assoc, cGq, Matrix.zero_mul]
    have cGS : cT s c * G * S = 0 := by rw [pS, ← Matrix.mul_assoc, cGp, Matrix.zero_mul]
    rw [hM1]
    simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, cGX, cGY, cGS, Matrix.zero_mul, smul_zero,
      add_zero]
  · intro x hx
    have ux : u *ᵥ x = 0 := by rw [hu, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    have Yx : Y *ᵥ x = 0 := by rw [Yu, ← Matrix.mulVec_mulVec, ux, Matrix.mulVec_zero]
    have Sx : S *ᵥ x = 0 := by rw [Su, ← Matrix.mulVec_mulVec, ux, Matrix.mulVec_zero]
    have hXc : X = c * (cT s c' * G * ν * q) := by rw [hX, hp]; simp only [Matrix.mul_assoc]
    rw [hM1, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec x X Y]
    simp only [Yx, Sx, Matrix.mulVec_zero, add_zero, smul_zero]
    rw [hXc, Matrix.mulVec_mulVec]
  · have AMAi : A * M * Ai = 1 + (2:R) • X + (2:R) • Y + (4 * t) • (S + X * Y) := by
      have AXY : A * (X * Y) * Ai = (4:R) • (X * Y) := by
        rw [← Matrix.mul_assoc, AX, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, YAi, Matrix.mul_smul, smul_smul]
        norm_num
      rw [hM, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
        Matrix.add_mul, AAi, AX, AY, Matrix.smul_mul, XAi, YAi, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.add_mul, AS, Matrix.smul_mul, SAi, AXY]
      module
    rw [AMAi, hMi, hνd]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX, z XS,
      z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
    linear_combination (norm := module) ht • (S + X * Y)
